-- Prove2me | solution 1 for positiveOriginLocusPrincipleExtendsToAnyNonpolarPointV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:55:53.574176+00:00
-- url     : https://prove2.me/submissions/8bee9724-0f11-42b5-ae7c-2ab7a447f482

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_db.hex_43.Thm_Kyprianou_Ch03_levyCommonMeasurableVersionV1
import Theorems.hex_de.hex_46.Thm_Kyprianou_Ch01_independentLevyProductSum
import Theorems.hex_7c.hex_17.Thm_Kyprianou_Ch01_isLevyProcess_realScale
import Theorems.hex_9d.hex_2f.Thm_Kyprianou_Ch05_positiveCountSectionTransfersPolarityV1
import Theorems.hex_8a.hex_db.Thm_Kyprianou_Ch05_rateOneRealPoissonCountExistsV1
import Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_42.hex_f0.Thm_Kyprianou_Ch06_WorkerA_publishedLevyToChapterSixSource
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem solution
    (hOrigin : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : NNReal → Ω → ℝ), IsRealLevyProcess P Z →
      ∀ s : ℕ → NNReal, (∀ n, 0 < s n) → Tendsto s atTop (𝓝 0) →
      (∀ n, ∀ᵐ w ∂P, Z (s n) w ≠ 0) →
      0 < P {w | ∃ t : NNReal, 0 < t ∧ Z t w = 0} →
      0 < volume {y | 0 < P {w | ∃ t : NNReal, 0 < t ∧ Z t w = y}})
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X) (hNon : ¬ IsCompoundPoissonProcess P X) :
    {x | 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}}.Nonempty →
      0 < volume {x | 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}} := by
  have nonCompoundRealLevyCountableLevelsAvoidedAlongPositiveTimesApproachingZeroV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
      (hNon : ¬ IsCompoundPoissonProcess P X) (a : ℕ → ℝ) :
      ∃ s : ℕ → NNReal, (∀ n, 0 < s n) ∧ Tendsto s atTop (𝓝 0) ∧
        ∀ n, ∀ᵐ w ∂P, ∀ k, X (s n) w ≠ a k := by
    let r (n : ℕ) : ℝ := (((n:ℝ)+1))⁻¹
    have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
    have hr0 : Tendsto r atTop (𝓝 0) := by
      apply tendsto_inv_atTop_zero.comp
      refine tendsto_atTop.2 fun a => ?_
      obtain ⟨N,hN⟩ := exists_nat_ge a
      filter_upwards [eventually_ge_atTop N] with n hn
      exact hN.trans (by exact_mod_cast (show N ≤ n+1 by omega))
    have hZero' (k : ℕ) := Kyprianou.Ch06.Bridges.nonCompoundRealLevyFixedLevelAlmostEveryTimeV2 P X hX hNon (a k)
    have hZero : ∀ᵐ t : ℝ ∂volume, 0 < t → ∀ k, P {w | X t.toNNReal w = a k} = 0 := by
      have hh (k : ℕ) := (ae_restrict_iff' measurableSet_Ioi).mp (hZero' k)
      filter_upwards [ae_all_iff.2 hh] with t ht ht' k
      exact ht k ht'
    have hq (n : ℕ) : ∃ t ∈ Ioo 0 (r n), ∀ k, P {w | X t.toNNReal w = a k} = 0 := by
      let U := Ioo 0 (r n)
      have hp : 0 < volume U := isOpen_Ioo.measure_pos volume ⟨r n/2,⟨by linarith [hr n],by linarith [hr n]⟩⟩
      have hne : volume.restrict U ≠ 0 := by
        intro hx
        have h : (volume.restrict U) univ = 0 := by simp [hx]
        rw [Measure.restrict_apply_univ] at h
        exact hp.ne' h
      letI : NeZero (volume.restrict U) := ⟨hne⟩
      have hp' : ∀ᵐ t ∂volume.restrict U, t ∈ U ∧ ∀ k, P {w | X t.toNNReal w = a k} = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hZero] with t ht hz
        exact ⟨ht,hz ht.1⟩
      exact hp'.exists
    choose t ht hz using hq
    let s (n : ℕ) := (t n).toNNReal
    have hs (n : ℕ) : 0 < s n := Real.toNNReal_pos.mpr (ht n).1
    refine ⟨s,hs,?_,?_⟩
    · apply NNReal.tendsto_coe.mp
      rw [NNReal.coe_zero]
      exact squeeze_zero (fun _ => NNReal.coe_nonneg _) (fun n => by
        change ((t n).toNNReal:ℝ) ≤ r n
        rw [Real.coe_toNNReal _ (ht n).1.le]
        exact (ht n).2.le) hr0
    · intro n
      apply ae_all_iff.2
      intro k
      rw [ae_iff]
      simpa only [not_not] using hz n k
  classical
  intro ⟨x,hx⟩
  by_contra! hNull
  let C := {x | 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}}
  have hC : volume C = 0 := le_antisymm hNull bot_le
  let X₀ (t : NNReal) (w : Ω) := if t = 0 then 0 else X t w
  have hX₀ : IsLevyProcess X₀ P := Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX
  obtain ⟨Y,hY,hYm,he⟩ := Kyprianou.Ch03.levyCommonMeasurableVersionV1 P X₀ hX₀
  have hYX : ∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → Y t w = X t w := by
    filter_upwards [he] with w hw t ht
    rw [hw t]
    simp [X₀,ht.ne']
  have hHitEq (z : ℝ) : P {w | ∃ t : NNReal, 0 < t ∧ Y t w = z} =
      P {w | ∃ t : NNReal, 0 < t ∧ X t w = z} := by
    apply measure_congr
    filter_upwards [hYX] with w hw
    change (∃ t : NNReal, 0 < t ∧ Y t w = z) = (∃ t : NNReal, 0 < t ∧ X t w = z)
    apply propext
    constructor <;> rintro ⟨t,ht,he'⟩
    · exact ⟨t,ht,(hw t ht).symm.trans he'⟩
    · exact ⟨t,ht,(hw t ht).trans he'⟩
  obtain ⟨Λ,mΛ,Q,hQ,N,hN,hNm,hMono,hOne⟩ := Kyprianou.Ch05.rateOneRealPoissonCountExistsV1
  letI : MeasurableSpace Λ := mΛ
  letI : IsProbabilityMeasure Q := hQ
  let Z : NNReal → Ω × Λ → ℝ := fun t p => Y t p.1 - x * (N t p.2 : ℝ)
  have hZm (t : NNReal) : Measurable (Z t) :=
    ((hYm t).comp measurable_fst).sub (measurable_const.mul
      ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp ((hNm t).comp measurable_snd)))
  have hZ : IsLevyProcess Z (P.prod Q) := by
    have hScaled := Kyprianou.Ch01.isLevyProcess_realScale Q (fun t w => (N t w : ℝ)) (-x) hN
    have hSm (t : NNReal) : Measurable (fun w => -x * (N t w : ℝ)) :=
      measurable_const.mul ((measurable_of_countable _).comp (hNm t))
    simpa only [Z,sub_eq_add_neg,neg_mul] using
      Kyprianou.Ch01.independentLevyProductSum P Q Y (fun t w => -x * (N t w : ℝ)) hY hScaled hYm hSm
  have hZ' := Kyprianou.Ch06.WorkerA.publishedLevyToChapterSixSource (P.prod Q) Z hZ hZm
  obtain ⟨s,hs,hsL,hs0⟩ := nonCompoundRealLevyCountableLevelsAvoidedAlongPositiveTimesApproachingZeroV1
    P X hX hNon (fun k => x * (k:ℝ))
  have hZ0 (n : ℕ) : ∀ᵐ p ∂P.prod Q, Z (s n) p ≠ 0 := by
    have hp := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q)).tendsto_ae.eventually (hs0 n)
    have hye := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q)).tendsto_ae.eventually hYX
    filter_upwards [hp,hye] with p hp he
    exact fun hz => hp (N (s n) p.2) ((he (s n) (hs n)).symm.trans (sub_eq_zero.mp hz))
  have hRet : 0 < (P.prod Q) {p | ∃ t : NNReal, 0 < t ∧ Z t p = 0} := by
    by_contra! hn
    have hz : (P.prod Q) {p | ∃ t : NNReal, 0 < t ∧ Z t p = 0} = 0 := le_antisymm hn bot_le
    have hY0 := Kyprianou.Ch05.positiveCountSectionTransfersPolarityV1 P Q Y N x hOne hz
    rw [hHitEq] at hY0
    exact (ne_of_gt hx) hY0
  have hZpos := hOrigin (P.prod Q) Z hZ' s hs hsL hZ0 hRet
  let B (k : ℕ) := (fun z : ℝ => z+x*(k:ℝ)) ⁻¹' C
  have hBk (k : ℕ) : volume (B k) = 0 := by
    change volume ((fun z : ℝ => z+x*(k:ℝ)) ⁻¹' C) = 0
    rw [show volume ((fun z : ℝ => z+x*(k:ℝ)) ⁻¹' C) = volume C from measure_preimage_add_right volume (x*(k:ℝ)) C]
    exact hC
  have hSub : {y | 0 < (P.prod Q) {p | ∃ t : NNReal, 0 < t ∧ Z t p = y}} ⊆ ⋃ k, B k := by
    intro y hy
    by_contra hy'
    have hNil (k : ℕ) : P {w | ∃ t : NNReal, 0 < t ∧ Y t w = y+x*(k:ℝ)} = 0 := by
      rw [hHitEq]
      have hb : y ∉ B k := fun h => hy' (mem_iUnion.mpr ⟨k,h⟩)
      exact le_antisymm (not_lt.mp hb) bot_le
    have hA (k : ℕ) : ∀ᵐ w ∂P, ¬∃ t : NNReal, 0 < t ∧ Y t w = y+x*(k:ℝ) := by
      rw [ae_iff]
      simpa only [not_not] using hNil k
    have hp := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q)).tendsto_ae.eventually (ae_all_iff.2 hA)
    have hNo : ∀ᵐ p ∂P.prod Q, ¬∃ t : NNReal, 0 < t ∧ Z t p = y := by
      filter_upwards [hp] with p hp
      rintro ⟨t,ht,he⟩
      exact hp (N t p.2) ⟨t,ht,by dsimp [Z] at he; linarith⟩
    rw [ae_iff] at hNo
    have hZero : (P.prod Q) {p | ∃ t : NNReal, 0 < t ∧ Z t p = y} = 0 := by
      simpa only [not_not] using hNo
    exact (ne_of_gt hy) hZero
  exact not_lt_of_ge ((measure_mono hSub).trans (le_of_eq (measure_iUnion_null hBk))) hZpos
