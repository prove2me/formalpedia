-- Prove2me | solution 1 for DynApproxIdx.Main.native_execute_mixed_substring_level
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:17:33.913745+00:00
-- url     : https://prove2.me/submissions/c53b3dfc-71e1-4b1a-bf13-6b36ff6db81d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c9.hex_4c.Def_DynApproxIdx_Main_NativeMixedFringeBody
import Theorems.hex_1e.hex_51.Thm_DynApproxIdx_Main_native_layout_mixed_substring_directory
import Theorems.hex_ed.hex_b7.Thm_DynApproxIdx_Main_native_execute_journal_preserving_run_level
import Theorems.hex_1d.hex_c8.Thm_DynApproxIdx_Main_native_execute_sampled_substring_half_level
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeSubstringLayerSplit NativeFringeLayerController NativeHalfFringeDispatch NativeMixedFringeDirectory NativeMixedFringeBody
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000

private theorem lengthEq (j : Layer) : NativeFringeLayerWidthStep.high j=j.work.first.vocab.length+Work.total j.work := by
  unfold NativeFringeLayerWidthStep.high
  cases h:j.work <;> rfl

private theorem stepOn {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n : ℕ) :
    run P ω s (n+1)=DynBrooks.step P ω (run P ω s n) := Function.iterate_succ_apply' ..

theorem solution : NativeMixedFringeBody.Spec := by
  intro σ w pc a j C h S P ω s ready here entry
  obtain ⟨_,_,atR,jump,atH,_,_⟩:=native_layout_mixed_substring_directory pc P here
  cases mode:a.directory.mode with
  | runs =>
    have args : NativeRunJournaledLayer.Ready (cap σ) C.wb j (observe s) ∧
        8*(NativeRunJournaledLayer.program.degree+1)*Nat.clog 2 (σ+3) ≤ w := by simpa only [Ready,mode] using ready
    have e : s.pc=runAt pc := by simpa only [mode,NativeWordFringePhaseSelect.destination] using entry
    obtain ⟨k,words,z,L,t,left,right,kt,wt,finish,outs,widths,ln,match_,x,y,tokens,growth,ordinal,stop,r60,r23,r63,ui,uo,frame,alive,peak⟩:=
      native_execute_journal_preserving_run_level σ w C.wb (runAt pc) j P ω s args.1 args.2 atR e
    let q:=run P ω s k
    let d:Config w:={q with pc:=advanceAt pc}
    have instruction : P[q.pc]?=some (.jmp (advanceAt pc)) := by rw [finish];exact jump
    have reach : run P ω s (k+1)=d := by rw [stepOn P ω s k,DynBrooks.step,instruction]
    have open_ : ¬ IsCompleted P q := by
      rintro ⟨⟨r,H⟩,_⟩
      rw [instruction] at H
      cases H
    have hb : k+1 ≤ NativeMixedFringeBody.budget a j := by simp only [NativeMixedFringeBody.budget,mode];omega
    refine ⟨k+1,words,z,L,t,left,right,hb,?_⟩
    dsimp only
    rw [reach]
    refine ⟨rfl,?_,?_,?_⟩
    · have output : Outputs (invocation a j C ω s.coinPos) (invocation a j C ω s.coinPos).job.top words (cap σ) j.next z L t left right := by
        simpa only [invocation,mode] using outs
      have names : L.length ≤ (invocation a j C ω s.coinPos).vocab.length+Work.total j.work := by
        simpa only [invocation,mode,lengthEq] using ln
      have history : journal a j C ω s d := by
        simp only [journal,mode]
        exact ⟨(peak k le_rfl).1,r60⟩
      refine ⟨wt,output,widths,names,fun i hi=>match_ i (.inr hi) (by omega),x,y,tokens,growth,ordinal,stop,r23,r63,ui,uo,history,?_⟩
      intro i lo scratch out heap dst header width spare
      have hp : (i < j.work.first.job.top ∨ j.work.first.job.top+words ≤ i) := by simpa only [invocation,mode] using heap
      have ds : (i < j.work.first.job.plan.dst ∨ j.work.first.job.last ≤ i) := by simpa only [invocation,mode] using dst
      have h' : (i < j.work.first.header+3 ∨ j.work.first.header+11 ≤ i) := by simpa only [invocation,mode] using header
      have p : i≠NativeRunJournaledLayer.slot j.work.first.header := by simpa only [otherFrame,invocation,mode] using spare
      exact frame i lo p scratch out hp ds h' width
    · intro i hi
      by_cases last:i=k
      · rw [last];exact open_
      · exact alive i (by omega)
    · intro i hi
      have up : (↑k:ℕ∞) ≤ ↑(k+1) := by exact_mod_cast (show k≤k+1 by omega)
      simp only [allowance,mode,Nat.cast_zero,add_zero]
      by_cases old:i≤k
      · exact (peak i old).2.trans (add_le_add le_rfl up)
      rw [show i=k+1 by omega,reach]
      exact (peak k le_rfl).2.trans (add_le_add le_rfl up)
  | pairs =>
    have args : NativeRunSampledLayer.Ready σ j S C h ω s := by simpa only [Ready,mode] using ready
    have e : s.pc=halfAt pc := by simpa only [mode,NativeWordFringePhaseSelect.destination] using entry
    obtain ⟨k,words,z,L,t,left,right,kt,wt,finish,match_,outs,widths,ln,growth,tokens,ordinal,stop,coins,per,tmp,new60,log,x,y,r23,r63,ui,uo,frame,alive,peak⟩:=
      native_execute_sampled_substring_half_level σ w (halfAt pc) j S C h P ω s args atH e
    let d:=run P ω s k
    have bound : k≤NativeMixedFringeBody.budget a j := by simpa only [NativeMixedFringeBody.budget,mode] using kt
    refine ⟨k,words,z,L,t,left,right,bound,finish,?_,alive,by simpa only [allowance,mode] using peak⟩
    have output : Outputs (invocation a j C ω s.coinPos) (invocation a j C ω s.coinPos).job.top words (cap σ) j.next z L t left right := by
      simpa only [invocation,mode] using outs
    have names : L.length ≤ (invocation a j C ω s.coinPos).vocab.length+Work.total j.work := by
      simpa only [invocation,mode] using ln
    have history : journal a j C ω s d := by
      simp only [journal,mode]
      exact ⟨coins,new60,log,per,tmp⟩
    refine ⟨wt,output,widths,names,fun i hi=>match_.mem i (.inr hi),x,y,tokens,growth,ordinal,stop,r23,r63,ui,uo,history,?_⟩
    intro i lo scratch out heap dst header width spare
    obtain ⟨side,jlog,nl⟩: (∀k∈(Work.req j.work),i≠(compiledView C j.work ω s.coinPos).1.job.plan.sideBase+k) ∧
        (i < C.top ∨ C.top+(NativeAllQuerySides.visit C.planes C.perm ω (Work.req j.work) C.temp s.coinPos).log.length ≤ i) ∧
        i∉(NativeAllQuerySides.visit C.planes C.perm ω (Work.req j.work) C.temp s.coinPos).log := by
      simpa only [otherFrame,invocation,mode] using spare
    have width19 : i < j.out ∨ j.out+(j.jobs.words j.name).length ≤ i := by
      have cap : (j.jobs.words j.name).length ≤ 19 := by cases j.jobs <;> simp [Tasks.words,Arm.words]
      omega
    exact frame i lo scratch width19 (by simpa only [invocation,mode] using heap) (by simpa only [invocation,mode] using dst)
      (by simpa only [invocation,mode] using header) side jlog nl width
