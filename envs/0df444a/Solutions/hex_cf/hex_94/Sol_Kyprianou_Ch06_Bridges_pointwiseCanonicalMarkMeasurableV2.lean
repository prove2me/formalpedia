-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.pointwiseCanonicalMarkMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:49:28.898141+00:00
-- url     : https://prove2.me/submissions/333fe369-daf0-4f2a-80a9-66b3558ba1a5

import Mathlib
import Theorems.hex_e4.hex_66.Thm_Kyprianou_Ch06_Bridges_universalMonotoneInverseClockV2
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_d6.hex_7c.Thm_Kyprianou_Ch06_canonicalPathMeasurablePrefixSupremum
import Theorems.hex_03.hex_eb.Thm_Kyprianou_Ch06_Bridges_excursionDepthDenseCoordinatesV2
import Theorems.hex_33.hex_c6.Thm_Kyprianou_Ch06_Bridges_liftValidIndexedExcursionV2
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Coordinate measurability suffices for indexed marks on every valid path. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (s : Omega → NNReal)
    (hX : ∀ t, Measurable (X t)) (hL : ∀ t, Measurable (L t))
    (hs : Measurable s) (hm : ∀ w, Monotone (fun t => L t w))
    (h0 : ∀ w, X 0 w = 0)
    (hrc : ∀ w t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hB : ∀ w t, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hv : ∀ w s z, indexedExcursionDataV2 X L s w = some z →
      ValidExcursionMarkV2 z) :
    Measurable (fun w => indexedExcursionV2 X L (s w) w) := by
  classical
  obtain ⟨R,A,hR,hA,hRA⟩ := Bridges.universalMonotoneInverseClockV2
  let a := fun w => excursionInverseClockLeftV2 L (s w) w
  let b := fun w => excursionInverseClockV2 L (s w) w
  have hinput : Measurable (fun w => ((fun t => L t w),s w)) :=
    (measurable_pi_lambda _ hL).prodMk hs
  have ha : Measurable a := by
    convert hA.comp hinput using 1
    funext w
    exact ((hRA (fun t => L t w) (hm w) (s w)).2).symm
  have hb : Measurable b := by
    convert hR.comp hinput using 1
    funext w
    exact ((hRA (fun t => L t w) (hm w) (s w)).1).symm
  let aa := fun w => (a w).untopD 0
  let bb := fun w => (b w).untopD 0
  have haa : Measurable aa := (WithTop.measurable_untopD 0).comp ha
  have hbb : Measurable bb := (WithTop.measurable_untopD 0).comp hb
  obtain ⟨M,hM,hMeq⟩ := canonicalPathMeasurablePrefixSupremum
  obtain ⟨Eval,hEval,hEvalEq⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  have hpath : Measurable (fun w t => X t w) := measurable_pi_lambda _ hX
  have hmax (T : Omega → NNReal) (hT : Measurable T) :
      Measurable (fun w => runningMaximum X (T w) w) := by
    convert (hM.comp (hT.prodMk hpath)).ennreal_toReal using 1
    funext w
    change sSup ((fun r => X r w) '' Icc 0 (T w)) =
      (M (T w,fun r => X r w)).toReal
    rw [hMeq _ (h0 w) (hrc w) (hB w)]
    exact (ENNReal.toReal_ofReal (by
      rw [← h0 w]
      exact le_csSup (hB w _) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩)).symm
  have hma := hmax aa haa
  have hmb := hmax bb hbb
  let life : Omega → WithTop NNReal := fun w => if b w = ⊤ then ⊤ else
    (((b w).untopD 0 - (a w).untopD 0 : NNReal) : WithTop NNReal)
  let path (w : Omega) (r : NNReal) :=
    if life w ≠ ⊤ ∧ (life w).untopD 0 ≤ r then
      runningMaximum X ((b w).untopD 0) w - runningMaximum X ((a w).untopD 0) w
    else X ((a w).untopD 0+r) w - runningMaximum X ((a w).untopD 0) w
  have hl : Measurable life := Measurable.ite (measurableSet_eq_fun hb measurable_const)
    measurable_const (WithTop.measurable_coe.comp (hbb.sub haa))
  have hp : Measurable path := by
    apply measurable_pi_lambda
    intro r
    have he : Measurable (fun w => X (aa w+r) w) := by
      convert hEval.comp (hpath.prodMk (haa.add measurable_const)) using 1
      funext w
      exact (hEvalEq _ (hrc w) _).symm
    have hS : MeasurableSet {w | life w ≠ ⊤ ∧ (life w).untopD 0 ≤ r} :=
      (measurableSet_eq_fun hl measurable_const).compl.inter
        (measurableSet_le (α := NNReal) ((WithTop.measurable_untopD 0).comp hl) measurable_const)
    exact Measurable.ite hS (hmb.sub hma) (he.sub hma)
  let q := TopologicalSpace.denseSeq NNReal
  let depth (w : Omega) := ⨆ n : Nat,
    if 0 < q n ∧ (q n : WithTop NNReal) < life w
    then ENNReal.ofReal (-path w (q n)) else 0
  have hd : Measurable depth := Measurable.iSup fun n => by
    by_cases hn : 0 < q n
    · simp only [hn,true_and]
      exact Measurable.ite (measurableSet_lt measurable_const hl)
        (ENNReal.measurable_ofReal.comp ((measurable_pi_apply (q n)).comp hp).neg)
        measurable_const
    · simp only [hn,false_and,if_false]
      exact measurable_const
  let H := fun w => (runningMaximum X ((b w).untopD 0) w -
    runningMaximum X ((a w).untopD 0) w).toNNReal
  have hH : Measurable H :=
    continuous_real_toNNReal.measurable.comp (hmb.sub hma)
  let terminal (w : Omega) : Option NNReal :=
    if life w = ⊤ then none else some (path w ((life w).untopD 0)).toNNReal
  have ht : Measurable terminal := by
    have hsome : Measurable (Option.some : NNReal → Option NNReal) := by
      unfold instMeasurableOptionExcursionV2
      exact measurable_comap_iff.mpr measurable_inl
    have he : terminal = fun w => if life w = ⊤ then none else some (H w) := by
      funext w
      by_cases h : life w = ⊤
      · rw [show terminal w = none from if_pos h,if_pos h]
      · simp [terminal,h,path,H] <;> rfl
    rw [he]
    exact Measurable.ite (measurableSet_eq_fun hl measurable_const)
      measurable_const (hsome.comp hH)
  let f : Omega → ExcursionMarkDataV2 := fun w => (path w,life w,depth w,terminal w)
  have hf : Measurable f := hp.prodMk (hl.prodMk (hd.prodMk ht))
  let E := {w | a w < b w}
  have hE : MeasurableSet E := measurableSet_lt ha hb
  let g := fun w => indexedExcursionV2 X L (s w) w
  have hgood (w : Omega) :
      (w ∈ E → ∃ m : ExcursionMarkV2, g w = some m ∧ m.val = f w) ∧
      (w ∉ E → g w = none) := by
    have hw := hv w (s w)
    constructor
    · intro he
      let z : ExcursionMarkDataV2 := (path w,life w,
        ⨆ r : {r : NNReal // 0 < r ∧ (r : WithTop NNReal) < life w},
          ENNReal.ofReal (-path w r.val),terminal w)
      have hz : indexedExcursionDataV2 X L (s w) w = some z := by
        unfold indexedExcursionDataV2
        dsimp only
        rw [if_pos (show a w < b w from he)]
      have hvz := hw z hz
      have hzf : z = f w := by
        dsimp [z,f,depth]
        have h := Bridges.excursionDepthDenseCoordinatesV2 (path w) (life w) q
          (TopologicalSpace.denseRange_denseSeq NNReal) hvz.2.2.1
        exact congrArg (fun d : ENNReal => (path w,life w,d,terminal w)) h
      obtain ⟨m,hmv,hmi⟩ := Bridges.liftValidIndexedExcursionV2 X L (s w) w z hz hvz
      exact ⟨m,hmi,hmv.trans hzf⟩
    · intro he
      dsimp only [g]
      unfold indexedExcursionV2 indexedExcursionDataV2
      dsimp only
      rw [if_neg (show ¬ a w < b w from he)]
      rfl

  change Measurable g
  intro D hD
  unfold instMeasurableOptionExcursionV2 at hD
  obtain ⟨B,hB,hBD⟩ := MeasurableSpace.measurableSet_comap.mp hD
  have hC' : MeasurableSet (Sum.inl ⁻¹' B : Set ExcursionMarkV2) :=
    measurable_inl hB
  unfold instMeasurableSpaceExcursionMarkV2 at hC'
  obtain ⟨C,hC,hCC⟩ := MeasurableSpace.measurableSet_comap.mp hC'
  let V := if Sum.inr () ∈ B then Eᶜ ∪ (E ∩ f ⁻¹' C) else E ∩ f ⁻¹' C
  have hV : MeasurableSet V := by
    dsimp [V]
    split
    · exact hE.compl.union (hE.inter (hf hC))
    · exact hE.inter (hf hC)
  have heq : g ⁻¹' D = V := by
    ext w
    rw [← hBD]
    by_cases hEw : w ∈ E
    · obtain ⟨m,hm',hval⟩ := (hgood w).1 hEw
      have hc : Sum.inl m ∈ B ↔ f w ∈ C := by
        have hh : m ∈ Sum.inl ⁻¹' B ↔ m ∈ (fun z : ExcursionMarkV2 => z.val) ⁻¹' C := by rw [hCC]
        simpa only [mem_preimage,hval] using hh
      simp only [mem_preimage,hm',V]
      by_cases hb' : Sum.inr () ∈ B <;> simp [hb',hEw,hc]
    · have hnone := (hgood w).2 hEw
      simp only [mem_preimage,hnone,V]
      by_cases hb' : Sum.inr () ∈ B <;> simp [hb',hEw]
  rw [heq]
  exact hV
