-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_rejected_hard_query
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:56:49.410624+00:00
-- url     : https://prove2.me/submissions/e2227b7f-dc67-4482-a3ae-1abd513c7620

import Definitions.hex_3b.hex_a5.Def_DynApproxIdx_Main_NativeRejectedHardQuery
import Theorems.hex_16.hex_06.Thm_DynApproxIdx_Main_native_select_rejected_query_path
import Theorems.hex_32.hex_d9.Thm_DynApproxIdx_Main_native_run_exact_fallback_query_handler
import Theorems.hex_d5.hex_1e.Thm_DynApproxIdx_Main_native_commit_fixed_scale_operation

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeRejectedHardQuery DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeFallbackQueryHandler (ingressTime)
open DynApproxIdx.Main.NativeSnapshotFallback (snapshotTime)
set_option maxHeartbeats 1500000

private theorem consecutive {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl

private theorem firstComplete {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (t : ℕ)
    (done : IsCompleted P (run P η s t)) (earlier : ∀j<t,¬IsCompleted P (run P η s j)) :
    complete P η s=some (run P η s t) ∧ time P η s=(t : ℕ∞) := by
  classical
  have reached : ∃n,IsCompleted P (run P η s n) := ⟨t,done⟩
  have min := Nat.find_min' reached done
  have eq : Nat.find reached=t := by
    refine le_antisymm min (Nat.le_of_not_gt (fun h=>earlier _ h (Nat.find_spec reached)))
  refine ⟨?_,?_⟩
  · simp [complete,reached,eq]
  · unfold time
    refine le_antisymm (iInf_le_of_le t (iInf_le_of_le done le_rfl)) (le_iInf (fun j=>le_iInf (fun h=>?_)))
    exact ENat.natCast_le_natCast.mpr (Nat.le_of_not_gt (fun h0=>earlier _ h0 h))


private def observe {w : ℕ} (u : Config w) : NatState := ⟨fun j=>(u.mem j).toNat,u.input,u.output⟩
private theorem observed {w : ℕ} (u : Config w) : Matches (observe u) (view u) := ⟨fun _ _=>rfl,rfl,rfl⟩

private theorem peakJoin {w : ℕ} {a b d : Config w} {X Y : ℕ}
    (first : usedCells b≤usedCells a+(X : ℕ)) (later : usedCells d≤usedCells b+(Y : ℕ)) :
    usedCells d≤usedCells a+(X+Y : ℕ) := by
  calc
    usedCells d ≤ usedCells b+(Y : ℕ) := later
    _ ≤ (usedCells a+(X : ℕ))+(Y : ℕ) := add_le_add_left first _
    _ = usedCells a+(X+Y : ℕ) := by rw [ENat.coe_add,add_assoc]

theorem solution : NativeRejectedHardQuery.Spec := by
  intro σ w frame B top root inv a b tmp k count tree names P T κ s setup wide R η hard rejected commit next c atStart code start
  obtain ⟨pos,flagWide,fallbackWide,commitWide⟩:=wide
  obtain ⟨g,gb,gate,gateInput,gateOutput,gateHeap,gateEarly,gatePeak⟩:=native_select_rejected_query_path σ w flagCell hard rejected
    true R η c s (by decide) setup.cellsFit.1 pos flagWide atStart code.gate start setup.rejection
  let c₁:=run R η c g
  let state:=observe c₁
  have reuse (j : ℕ) (outside : Outside 64 j) (no7 : j≠7) (no8 : j≠8) : state.mem j=s.mem j :=
    (congrArg BitVec.toNat (gateHeap j outside no7 no8)).trans (start.mem j outside)
  have dataIn : state.input=s.input := gateInput.trans start.input
  have ready := setup.fallback state dataIn reuse
  obtain ⟨f,out,fb,correct,endF,inpF,outF,heapF,earlyF,peakF⟩:=native_run_exact_fallback_query_handler
    σ w frame B top root inv a b tmp k tree names P T [] κ state ready fallbackWide R η rejected c₁ gate
    code.fallback (observed c₁)
  let c₂:=run R η c₁ f
  let c₃:={c₂ with pc:=commit}
  have jmp : run R η c₂ 1=c₃ := by
    change step R η c₂=c₃
    simp [step,c₂,endF,code.return_,c₃]
  have counter : (observe c₃).mem commitCell=count := by
    obtain ⟨low,aAway,bAway,safe⟩:=setup.preserved
    exact (congrArg BitVec.toNat ((heapF _ low aAway bAway safe).trans (gateHeap _ (Or.inr low) (by omega) (by omega)))).trans
      ((start.mem _ (Or.inr low)).trans setup.countAt)
  obtain ⟨z,zb,endZ,done,_,_,countZ,inputZ,outputZ,heapZ,earlyZ,peakZ⟩:=native_commit_fixed_scale_operation
    σ w count commit next R η c₃ (observe c₃) (by decide) setup.cellsFit.2 setup.countFit commitWide rfl code.commit code.next
    (observed c₃) inpF counter
  let t:=g+(f+(1+z))
  let final:=run R η c₃ z
  have executed : run R η c t=final := by
    unfold t final
    rw [consecutive,consecutive,consecutive,jmp]
  have finish : IsCompleted R (run R η c t) := executed.symm ▸ done
  have early (i : ℕ) (lt : i < t) : ¬IsCompleted R (run R η c i) := by
    by_cases ig : i < g
    · exact gateEarly _ ig
    · by_cases if_ : i < g+f
      · rw [show i=g+(i-g) by omega,consecutive]
        exact earlyF _ (by omega)
      · by_cases atJmp : i=g+f
        · rw [atJmp,consecutive]
          rintro ⟨⟨r,instruction⟩,_⟩
          rw [endF,code.return_] at instruction
          exact Instr.noConfusion (Option.some.inj instruction)
        · rw [show i=g+(f+(1+(i-(g+f+1)))) by omega,consecutive,consecutive,consecutive,jmp]
          exact earlyZ _ (by dsimp [t] at lt;omega)
  obtain ⟨complete_,actual⟩:=firstComplete R η c t finish early
  have gBound : g≤gateTime := gb
  have zBound : z≤commitTime := zb
  refine ⟨t,out,by unfold t work;omega,correct,executed ▸ endZ,complete_,actual,executed ▸ inputZ,?_,executed ▸ countZ,?_,?_⟩
  · rw [executed,outputZ]
    change c₂.output=c.output++out
    exact outF.trans (congrArg (fun y=>y++out) gateOutput)
  · intro j prop no
    obtain ⟨low,aAway,bAway,tempAway⟩:=prop
    rw [executed]
    exact (heapZ j (Or.inr low) no).trans ((heapF j low aAway bAway tempAway).trans
      (gateHeap j (Or.inr low) (by omega) (by omega)))
  · intro i bound
    let F:=ingressTime frame P.length+snapshotTime tree T.length+136
    by_cases ig : i≤g
    · have h:=gatePeak _ ig
      refine ⟨h.1,h.2.trans ?_⟩
      exact add_le_add_right (ENat.natCast_le_natCast.mpr (by unfold space gateTime;omega)) _
    · by_cases if_ : i≤g+f
      · rw [show i=g+(i-g) by omega,consecutive]
        obtain ⟨coin,peak⟩:=peakF (i-g) (by omega)
        obtain ⟨coinA,peakA⟩:=gatePeak g le_rfl
        have both : usedCells (run R η c₁ (i-g))≤usedCells c+(gateTime+F : ℕ) := peakJoin peakA peak
        exact ⟨coin.trans coinA,both.trans (add_le_add_right (ENat.natCast_le_natCast.mpr (by unfold space F;omega)) _)⟩
      · rw [show i=g+(f+(1+(i-(g+f+1)))) by omega,consecutive,consecutive,consecutive,jmp]
        obtain ⟨coin,peak⟩:=peakZ (i-(g+f+1)) (by dsimp [t] at bound;omega)
        obtain ⟨coinA,peakA⟩:=gatePeak g le_rfl
        obtain ⟨coinB,peakB⟩:=peakF f le_rfl
        have spaceB : usedCells c₃≤usedCells c+(gateTime+F : ℕ) := peakJoin peakA peakB
        exact ⟨coin.trans (coinB.trans coinA),peakJoin spaceB peak⟩
