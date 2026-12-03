-- Prove2me | solution 1 for configurationAgreementBeforeStrictCrossingV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T09:31:19.666966+00:00
-- url     : https://prove2.me/submissions/a0f57cec-c9a9-4f6d-8bdf-477225a9f65d

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Filter
private theorem markAgreementBeforeStrictCrossingV9 {Ω : Type}
    (X Y : NNReal → Ω → ℝ) (L K : NNReal → Ω → NNReal)
    (w : Ω) (s t : NNReal)
    (hY : ∀ u ≤ t, Y u w = X u w)
    (hK : ∀ u < t, K u w = L u w)
    (hLcross : s < L t w) (hKcross : s < K t w) :
    ∀ r : NNReal, r ≤ s →
    indexedExcursionV2 X L r w = indexedExcursionV2 Y K r w := by
  have hmax (u : NNReal) (hu : u ≤ t) : runningMaximum Y u w = runningMaximum X u w := by
    unfold runningMaximum
    congr 1
    ext a
    constructor <;> rintro ⟨v,hv,rfl⟩
    · exact ⟨v,hv,(hY v (hv.2.trans hu)).symm⟩
    · exact ⟨v,hv,hY v (hv.2.trans hu)⟩
  have hBound (r : NNReal) (hr : r ≤ s) :
      excursionInverseClockV2 L r w ≤ (t : WithTop NNReal) :=
    sInf_le ⟨t,hr.trans_lt hLcross,rfl⟩
  have hBoundK (r : NNReal) (hr : r ≤ s) :
      excursionInverseClockV2 K r w ≤ (t : WithTop NNReal) :=
    sInf_le ⟨t,hr.trans_lt hKcross,rfl⟩
  have hInv (r : NNReal) (hr : r ≤ s) :
      excursionInverseClockV2 L r w = excursionInverseClockV2 K r w := by
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨u,hu,rfl⟩
      by_cases hut : u < t
      · exact sInf_le ⟨u,by change r < L u w; rw [← hK u hut]; exact hu,rfl⟩
      · exact (hBound r hr).trans (WithTop.coe_le_coe.mpr (le_of_not_gt hut))
    · apply le_sInf
      rintro _ ⟨u,hu,rfl⟩
      by_cases hut : u < t
      · exact sInf_le ⟨u,by change r < K u w; rw [hK u hut]; exact hu,rfl⟩
      · exact (hBoundK r hr).trans (WithTop.coe_le_coe.mpr (le_of_not_gt hut))
  intro r hr
  have hLeft : excursionInverseClockLeftV2 L r w = excursionInverseClockLeftV2 K r w := by
    unfold excursionInverseClockLeftV2
    congr 1
    congr 1
    ext a
    constructor <;> rintro ⟨u,hu,rfl⟩
    · exact ⟨u,hu,(hInv u (hu.le.trans hr)).symm⟩
    · exact ⟨u,hu,hInv u (hu.le.trans hr)⟩
  let a := excursionInverseClockLeftV2 K r w
  let b := excursionInverseClockV2 K r w
  change indexedExcursionV2 X L r w = indexedExcursionV2 Y K r w
  suffices he : indexedExcursionDataV2 X L r w = indexedExcursionDataV2 Y K r w by
    unfold indexedExcursionV2
    rw [he]
  let life := if b = ⊤ then ⊤ else ((b.untopD 0-a.untopD 0 : NNReal) : WithTop NNReal)
  let path (Z : NNReal → Ω → ℝ) (q : NNReal) : ℝ :=
    if life ≠ ⊤ ∧ life.untopD 0 ≤ q then
      runningMaximum Z (b.untopD 0) w - runningMaximum Z (a.untopD 0) w
    else Z (a.untopD 0 + q) w - runningMaximum Z (a.untopD 0) w
  let pack (f : NNReal → ℝ) : Option ExcursionMarkDataV2 :=
    some (f,life,⨆ q : {q : NNReal // 0 < q ∧ (q : WithTop NNReal) < life},
      ENNReal.ofReal (-f q.1), if life = ⊤ then none else some (f (life.untopD 0)).toNNReal)
  unfold indexedExcursionDataV2
  dsimp only
  rw [hInv r hr,hLeft]
  change (if a < b then pack (path X) else none) = (if a < b then pack (path Y) else none)
  by_cases hab : a < b
  · rw [if_pos hab,if_pos hab]
    congr 1
    funext q
    have hbfin := ne_top_of_le_ne_top WithTop.coe_ne_top (hBoundK r hr)
    obtain ⟨bv,hbv⟩ := WithTop.ne_top_iff_exists.mp hbfin
    obtain ⟨av,hav⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hab.trans_le le_top))
    have habv : av < bv := WithTop.coe_lt_coe.mp (hav ▸ hbv ▸ hab)
    have hbt : bv ≤ t := WithTop.coe_le_coe.mp (hbv ▸ hBoundK r hr)
    have hat : av ≤ t := habv.le.trans hbt
    change (bv : WithTop NNReal) = b at hbv
    change (av : WithTop NNReal) = a at hav
    have hLife : life = ((bv-av : NNReal) : WithTop NNReal) := by
      simp only [life, ← hbv, ← hav, WithTop.coe_ne_top, if_false, WithTop.untopD_coe]
    unfold path
    rw [← hav,← hbv,WithTop.untopD_coe,WithTop.untopD_coe,hLife,WithTop.untopD_coe,
      hmax av hat,hmax bv hbt]
    by_cases hq : bv-av ≤ q
    · have hp : (((bv-av : NNReal) : WithTop NNReal) ≠ ⊤ ∧ bv-av ≤ q) :=
        ⟨WithTop.coe_ne_top,hq⟩
      simp only [if_pos hp]
    · have he : av+q ≤ t := by
        have hz : av+q ≤ bv := by
          rw [add_comm]
          exact (le_tsub_iff_right habv.le).mp (le_of_not_ge hq)
        exact hz.trans hbt
      simp only [WithTop.coe_ne_top, not_false_eq_true, true_and, hq, if_false, hY _ he]
  · rw [if_neg hab,if_neg hab]

theorem solution {Ω : Type}
    (X Y : NNReal → Ω → ℝ) (L K : NNReal → Ω → NNReal)
    (w : Ω) (s t : NNReal)
    (hY : ∀ u ≤ t, Y u w = X u w)
    (hK : ∀ u < t, K u w = L u w)
    (hLcross : s < L t w) (hKcross : s < K t w) :
    (preterminalExcursionConfigurationV2 X L w).restrict
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} =
    (preterminalExcursionConfigurationV2 Y K w).restrict
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := by
  classical
  let E := NNReal × ExcursionMarkV2
  let U := totalLocalTimeV2 L w
  let V := totalLocalTimeV2 K w
  have hlive : (s : WithTop NNReal) < U :=
    (WithTop.coe_lt_coe.mpr hLcross).trans_le (le_iSup (fun u => (L u w : WithTop NNReal)) t)
  have hV : (s : WithTop NNReal) < V :=
    (WithTop.coe_lt_coe.mpr hKcross).trans_le (le_iSup (fun u => (K u w : WithTop NNReal)) t)
  let A : Set E := {z | 0 < z.1 ∧ (z.1 : WithTop NNReal) < U ∧
    indexedExcursionV2 X L z.1 w = some z.2}
  let B : Set E := {z | 0 < z.1 ∧ (z.1 : WithTop NNReal) < V ∧
    indexedExcursionV2 Y K z.1 w = some z.2}
  let R : Set E := {a | a.1 ≤ s}
  have hR : MeasurableSet R := measurableSet_le measurable_fst measurable_const
  have hAB (a : E) (ha : a ∈ R) : a ∈ A ↔ a ∈ B := by
    change a.1 ≤ s at ha
    have haU : (a.1 : WithTop NNReal) < U := (WithTop.coe_le_coe.mpr ha).trans_lt hlive
    have haV := (WithTop.coe_le_coe.mpr ha).trans_lt hV
    change (0 < a.1 ∧ (a.1 : WithTop NNReal) < U ∧ indexedExcursionV2 X L a.1 w = some a.2) ↔ _
    change _ ↔ (0 < a.1 ∧ (a.1 : WithTop NNReal) < V ∧ indexedExcursionV2 Y K a.1 w = some a.2)
    rw [show indexedExcursionV2 X L a.1 w = indexedExcursionV2 Y K a.1 w from
      markAgreementBeforeStrictCrossingV9 X Y L K w s t hY hK hLcross hKcross a.1 ha]
    simp only [haU,haV,true_and]
  let e : {a : A // a.val ∈ R} ≃ {b : B // b.val ∈ R} := {
    toFun a := ⟨⟨a.val.val,(hAB _ a.property).mp a.val.property⟩,a.property⟩
    invFun b := ⟨⟨b.val.val,(hAB _ b.property).mpr b.val.property⟩,b.property⟩
    left_inv a := rfl
    right_inv b := rfl }
  ext D hD
  change ((Measure.sum (fun a : A => Measure.dirac a.val)).restrict R) D =
    ((Measure.sum (fun a : B => Measure.dirac a.val)).restrict R) D
  rw [Measure.restrict_apply hD,Measure.restrict_apply hD,Measure.sum_apply _ (hD.inter hR),
    Measure.sum_apply _ (hD.inter hR)]
  have step (z : E) : Measure.dirac z (D ∩ R) =
      if z ∈ R then Measure.dirac z D else 0 := by
    rw [Measure.dirac_apply' _ (hD.inter hR), Measure.dirac_apply' _ hD]
    by_cases hz : z ∈ R <;> by_cases hd : z ∈ D <;> simp [hz,hd]
  simp_rw [step]
  change (∑' a : A, {z : A | z.val ∈ R}.indicator (fun a => Measure.dirac a.val D) a) =
    (∑' b : B, {z : B | z.val ∈ R}.indicator (fun b => Measure.dirac b.val D) b)
  rw [← tsum_subtype,← tsum_subtype]
  exact (e.tsum_eq (fun b : {b : B // b.val ∈ R} => Measure.dirac b.val.val D))
