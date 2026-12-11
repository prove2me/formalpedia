-- Prove2me | solution 1 for DynApproxIdx.Main.native_finish_fixed_scale_query_from_ingress_buffer
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T02:20:30.734135+00:00
-- url     : https://prove2.me/submissions/2c0bc76e-ea64-40a6-8b79-328c7d1c215b

import Definitions.hex_5e.hex_83.Def_DynApproxIdx_Main_NativeFinishEnteredQuery
import Theorems.hex_84.hex_5c.Thm_DynApproxIdx_Main_native_copy_raw_pattern_on_late_rejection
import Theorems.hex_10.hex_82.Thm_DynApproxIdx_Main_native_finish_query_with_conditional_retention
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_8c.hex_50.Thm_DynApproxIdx_Main_native_preserve_signature_heap_frame

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeFinishEnteredQuery
open DynApproxIdx.Main.NativeFinishParsedQuery (Outcome controlTime sealCmd)
open DynApproxIdx.Main.NativePermanentEditLayout (inverse)
open DynApproxIdx.Main.NativeEnterRejectedMode (pattern)
open DynApproxIdx.Main.TemporarySideJournal (observe)
open DynApproxIdx.Main.NativeLetterIngress (rootAt highAt)
open DynApproxIdx.Main.FixedScaleController (header directory)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeSnapshotFallback (snapshotTime)
set_option maxHeartbeats 3200000

private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem consecutive {w : ℕ} (P : Program) (η : ℕ → BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl
private theorem observed {w : ℕ} (c : Config w) : Matches (observe c) (view c) :=
  ⟨fun _ _=>rfl,rfl,rfl⟩

theorem solution : NativeFinishEnteredQuery.Spec := by
  intro σ w U H B top root row pop k pc x names pat text κ P η c fast plain width copyWidth sealWidth routerWidth
    fallbackWidth pcAt placed
  let R:=cap σ
  let s:=observe c
  let entry:=routeAt pc
  let f:=FixedScaleQueryArena.frame U H
  let O:=NativeRetainIngressPattern.stored U H
  let V:=FixedScaleQueryArena.limit U H
  have scale := plain.finish.sealReady.scale
  have region := plain.copy.region
  have floor : 256 ≤ O := by unfold O NativeRetainIngressPattern.stored pattern;omega
  have inverseLow : 149 ≤ inverse U H := by unfold inverse NativePermanentEditLayout.start;omega
  have fBig : inverse U H+U < f := by unfold f FixedScaleQueryArena.frame FixedScaleQueryArena.limit;omega
  change O<f at fBig
  obtain ⟨minimum,rowFloor,rowFit,popFit,rootFit⟩:=plain.finish.sealReady.room
  obtain ⟨rowAt,popAt⟩:=plain.finish.sealReady.top
  obtain ⟨ticks,u,copyTimeBound,copyTrace,retained,uRow,uFrame,ui,uo,small,unchanged⟩:=
    native_copy_raw_pattern_on_late_rejection.1 R U H row pop pat s plain.copy rowFloor rowFit popFit rowAt popAt
  have headAt := leftAt placed
  have tailAt := afterAt placed
  rw [blen] at tailAt
  obtain ⟨steps,frontBound,entered,rel,early,peak⟩:=native_command_link load native_copy_raw_pattern_on_late_rejection.2
    σ w copyWidth s u ticks copyTrace P η pc c pcAt headAt (observed c)
  let c₁:=run P η c steps
  let v:=observe c₁
  have high (i : ℕ) (lo : 128 ≤ i) (apart : i < O ∨ O+pat.length ≤ i) (spill : i≠f+31) : v.mem i=s.mem i :=
    (rel.mem i (.inr lo)).trans (unchanged i (by simp [NativeCopyLateQueryPattern.modified];omega) spill apart)
  have past (i : ℕ) (lo : 128 ≤ i) (hi : i<O) : v.mem i=s.mem i := high i lo (.inl hi) (by omega)
  have ready : NativeFinishPreparedQuery.Input R U H B top root row pop k x names pat text κ v := by
    obtain ⟨fits,boundNames,boundPat,boundText⟩:=plain.finish.bounds
    have sealed : NativeSealQueryParse.Input R U H root row pop pat.length (2+κ.code) text.length k v := by
      obtain ⟨atH,atU,atRoot,atFlag⟩:=plain.finish.sealReady.fields
      obtain ⟨atM,atTag,atN,atK⟩:=plain.finish.sealReady.saved
      refine ⟨scale,plain.finish.sealReady.room,plain.finish.sealReady.queries,?_,?_,?_,plain.finish.sealReady.regions⟩
      · exact ⟨(past (header+5) (by decide) (by change 133<O;omega)).trans atH,
          (past (header+7) (by decide) (by change 135<O;omega)).trans atU,
          (past directory (by decide) (by change 160<O;omega)).trans atRoot,
          (past flagCell (by decide) (by change 140<O;omega)).trans atFlag⟩
      · exact ⟨(rel.mem 62 (.inl (by decide))).trans uRow,
          (high _ (by omega) plain.rowAway plain.frameAway).trans popAt⟩
      · exact ⟨(past 155 (by decide) (by omega)).trans atM,(past 156 (by decide) (by omega)).trans atTag,
          (past 131 (by decide) (by omega)).trans atN,(past 128 (by decide) (by omega)).trans atK⟩
    have inv : NativeLetterIngress.inverseAt (inverse U H) v.mem names := by
      intro i l look
      have idx := (List.getElem?_eq_some_iff.mp look).1
      have here : inverse U H+i<O := by unfold O NativeRetainIngressPattern.stored pattern;omega
      exact (past _ (by omega) here).trans (plain.finish.vocabulary i l look)
    have tree : rootAt B R top v root x ∧ highAt v root x := by
      cases x with
      | none=>exact ⟨plain.finish.tree,plain.finish.treeHigh⟩
      | some x =>
        obtain ⟨tree,roots⟩:=native_preserve_signature_heap_frame B R top 161 B top root s v x
          plain.finish.tree le_rfl le_rfl plain.finish.treeHigh (fun j lo topJ=>past j (by omega) (by unfold O NativeRetainIngressPattern.stored pattern;omega))
        refine ⟨tree,?_⟩
        change ∀j∈SignatureProvenance.roots v.mem root x,161 ≤ j
        rw [roots]
        exact plain.finish.treeHigh
    refine ⟨⟨sealed,plain.finish.bounds,plain.finish.paths,tree.1,tree.2,plain.finish.spelling,inv,plain.finish.rawWords⟩,?_⟩
    intro rejected i hi
    have addr : 128 ≤ O+i := by omega
    exact (rel.mem _ (.inr addr)).trans (retained rejected i hi)
  obtain ⟨more,restBound,effect,inputEnd,earlyRest,peakRest⟩:=
    native_finish_query_with_conditional_retention σ w U H B top root row pop k entry x names pat text κ P η c₁ fast
      ready width sealWidth routerWidth fallbackWidth entered tailAt
  have copyB : steps≤ copyTime pop pat.length := frontBound.trans (Nat.mul_le_mul_left _ copyTimeBound)
  have final : run P η c (steps+more)=run P η c₁ more := consecutive P η c steps more
  have c₁in : c₁.input=c.input := rel.input.trans ui
  have c₁out : c₁.output=c.output := rel.output.trans uo
  have coins : c₁.coinPos=c.coinPos := (peak steps le_rfl).1
  refine ⟨steps+more,?_,?_,final ▸ (inputEnd.trans c₁in),?_,?_⟩
  · omega
  · rw [final,Outcome]
    unfold Outcome at effect
    split
    · rename_i chosen
      rw [if_pos chosen] at effect
      obtain ⟨done,out,output,correct⟩:=effect
      exact ⟨done,out,output.trans (congrArg (·++out) c₁out),correct⟩
    · rename_i chosen
      rw [if_neg chosen] at effect
      obtain ⟨done,output,keep⟩:=effect
      refine ⟨done,output.trans c₁out,?_⟩
      intro j outside miss
      have n38 : j≠38 := by intro h;subst j;exact miss (by simp)
      exact (keep j outside miss).trans (BitVec.eq_of_toNat_eq
        ((rel.mem j outside).trans (small j n38 (by omega))))
  · intro j before
    by_cases earlier : j< steps
    · exact (early j earlier).2.2
    · rw [show j=steps+(j-steps) by omega,consecutive];exact earlyRest _ (by omega)
  · intro j bound
    let extra:=controlTime+(if 1 < pop then NativeRunStoredFallback.entryTime+snapshotTime x text.length+136 else 0)
    by_cases earlier : j≤ steps
    · have before : j ≤ copyTime pop pat.length+extra := by omega
      refine ⟨(peak j earlier).1,(peak j earlier).2.trans ?_⟩
      have h := add_le_add_right (ENat.natCast_le_natCast.mpr before) (usedCells c)
      simpa only [extra,Nat.add_assoc] using h
    · rw [show j=steps+(j-steps) by omega,consecutive]
      have h := peakRest (j-steps) (by omega)
      refine ⟨h.1.trans coins,h.2.trans ?_⟩
      calc
        _ ≤ (usedCells c+(steps : ℕ))+(extra : ℕ) := add_le_add_left (peak steps le_rfl).2 _
        _ ≤ (usedCells c+(copyTime pop pat.length : ℕ))+(extra : ℕ) :=
          add_le_add_left (add_le_add_right (ENat.natCast_le_natCast.mpr copyB) _) _
        _ = _ := by
          simp [extra,ENat.natCast_add,Nat.add_assoc,add_assoc]
