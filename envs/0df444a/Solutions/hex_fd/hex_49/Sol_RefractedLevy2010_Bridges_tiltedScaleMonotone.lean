-- Prove2me | solution 1 for RefractedLevy2010.Bridges.tiltedScaleMonotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:56:51.413364+00:00
-- url     : https://prove2.me/submissions/0f4f48a9-3502-46eb-bd5e-e0369aa1e220

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_e8.hex_a7.Thm_RefractedLevy2010_Bridges_classicalUpperExitExact
import Theorems.hex_4a.hex_d9.Thm_RefractedLevy2010_Bridges_classicalOneSidedRootTransform
import Theorems.hex_d8.hex_32.Thm_RefractedLevy2010_Bridges_scalePositiveOnInterior

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (p : ℝ) (hp : IsRoot X.ψ q p)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    Monotone (fun x : ℝ => Real.exp (-p*x)*W x) := by
  letI := X.isProbability
  intro i j hij
  by_cases hj : j < 0
  · simp [hW.1 i (hij.trans_lt hj),hW.1 j hj]
  by_cases hi : i < 0
  · simpa only [hW.1 i hi,mul_zero] using
      mul_nonneg (Real.exp_pos (-p*j)).le (hW.2.1 j (le_of_not_gt hj))
  by_cases he : i = j
  · rw [he]
  have hj0 : 0 < j := (le_of_not_gt hi).trans_lt (lt_of_le_of_ne hij he)
  have hWj := Bridges.scalePositiveOnInterior X hX q hq W hW j hj0
  let U := baseProcess X i
  have hT : upper U j = upper X.X (j-i) := by
    funext ω
    have heq (t : ℝ≥0) : j < i + X.X t ω ↔ j-i < X.X t ω := by constructor <;> intro h <;> linarith
    simp only [upper,U,baseProcess,heq]
  have hExact := Bridges.classicalUpperExitExact X hX q hq W hW j hj0 i hij
  change exitValue P q (upper U j) {ω | upper U j ω < lower U 0 ω} = W i/W j at hExact
  obtain ⟨hTm,hAll⟩ := Bridges.classicalOneSidedRootTransform X hX q hq p hp (j-i) (sub_nonneg.mpr hij)
  have hm : Measurable (upper U j) := hT ▸ hTm
  have hbd : W i/W j ≤ Real.exp (-p*(j-i)) := by
    rw [← hExact,← hAll,← hT]
    unfold exitValue
    simp only [mem_univ,true_and]
    have H : Integrable (fun ω => if upper U j ω < ⊤ then
        Real.exp (-q*(upper U j ω).toReal) else 0) P := (integrable_const (1 : ℝ)).mono'
      ((((measurable_const.mul hm.ennreal_toReal).exp).ite
        (measurableSet_lt hm measurable_const) measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun ω => by
        by_cases h : upper U j ω < ⊤
        · rw [if_pos h,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ENNReal.toReal_nonneg)
        · simp only [if_neg h,norm_zero,zero_le_one])
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_) H ?_
    · dsimp only; split <;> positivity
    · exact Eventually.of_forall fun ω => by
        dsimp only
        split_ifs with h htop htop
        · exact le_rfl
        · exact False.elim (htop h.2)
        · exact (Real.exp_pos _).le
        · exact le_rfl
  have hbd' := (div_le_iff₀ hWj).mp hbd
  calc
    _ ≤ Real.exp (-p*i)*(Real.exp (-p*(j-i))*W j) := mul_le_mul_of_nonneg_left hbd' (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc,← Real.exp_add]; ring_nf
