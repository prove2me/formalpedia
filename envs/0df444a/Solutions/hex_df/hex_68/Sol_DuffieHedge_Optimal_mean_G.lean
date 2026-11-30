-- Prove2me | solution 1 for DuffieHedge.Optimal.mean_G
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:46:03.124364+00:00
-- url     : https://prove2.me/submissions/1b2a6ab7-eb06-4c44-9f2d-11cca19903d8

import Mathlib
import Definitions.hex_f3.hex_4b.Def_DuffieHedge_Optimal_Basic
import Theorems.hex_99.hex_2c.Thm_Peng1990_SMP_semimart_of_itoProcess
import Theorems.hex_d9.hex_51.Thm_Peng1990_SMP_semimart_expect_mul
import Theorems.hex_67.hex_1f.Thm_Peng1990_SMP_semimart_memLp
import Theorems.hex_78.hex_42.Thm_Peng1990_SMP_ito_zero

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace DuffieHedge.Optimal.MG

open Peng1990.SMP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem prog_sm {E : Type*} [TopologicalSpace E] {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E}
    (hX : IsStronglyProgressive 𝓕 X) (T : ℝ≥0) :
    ∃ g : ℝ × Ω → E, StronglyMeasurable g ∧ ∀ r ω, r ≤ (T : ℝ) → g (r, ω) = X r.toNNReal ω := by
  refine ⟨fun q => X (min q.1.toNNReal T) q.2, ?_, ?_⟩
  · have h := hX T
    let φ : ℝ × Ω → Set.Iic T × Ω := fun q =>
      (⟨min q.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩, q.2)
    have hφ : @Measurable _ _ _ (Subtype.instMeasurableSpace.prod (𝓕 T)) φ := by
      apply Measurable.prodMk
      · exact ((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk
      · exact measurable_snd.mono le_rfl (𝓕.le T)
    exact h.comp_measurable hφ
  · intro r ω hr
    simp only
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr)]

theorem ae_fst_mem {ν : Measure Ω} [SFinite ν] (t : ℝ) :
    ∀ᵐ q ∂((volume.restrict (Set.Icc (0 : ℝ) t)).prod ν), q.1 ∈ Set.Icc (0 : ℝ) t := by
  have : (volume.restrict (Set.Icc (0 : ℝ) t)).prod ν =
      ((volume : Measure ℝ).prod ν).restrict (Set.Icc 0 t ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [this]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq using hq.1

theorem prog_aesm {E : Type*} [TopologicalSpace E] {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E}
    (hX : IsStronglyProgressive 𝓕 X) (ν : Measure Ω) [SFinite ν] (t : ℝ≥0) :
    AEStronglyMeasurable (fun q : ℝ × Ω => X q.1.toNNReal q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod ν) := by
  obtain ⟨g, hg, hgX⟩ := prog_sm hX t
  refine hg.aestronglyMeasurable.congr ?_
  filter_upwards [ae_fst_mem (ν := ν) (t : ℝ)] with q hq
  exact hgX q.1 q.2 hq.2

theorem memLp2_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (h : ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ < ⊤) : MemLp f 2 μ := by
  refine ⟨hf, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by simp)]
  simpa [ENNReal.rpow_natCast] using h

theorem L2F_memLp2 {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {T : ℝ≥0}
    {φ : ℝ≥0 → Ω → ℝ} (h : L2F 𝓕 P T φ) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (fun q : ℝ × Ω => φ q.1.toNNReal q.2) 2
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := by
  refine memLp2_of_lintegral (prog_aesm h.1 P t) ?_
  have hae := (prog_aesm h.1 P t).enorm.pow_const 2
  rw [lintegral_prod_symm _ hae]
  refine lt_of_le_of_lt ?_ h.2
  refine lintegral_mono fun ω => ?_
  exact lintegral_mono_set (Set.Icc_subset_Icc le_rfl (by exact_mod_cast ht))

theorem momBdd_memLp2 {𝓕 : Filtration ℝ≥0 mΩ} {Q : Measure Ω} [IsFiniteMeasure Q] {T : ℝ≥0}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyProgressive 𝓕 X) (hm : MomBdd Q T 2 X) {t : ℝ≥0}
    (ht : t ≤ T) :
    MemLp (fun q : ℝ × Ω => X q.1.toNNReal q.2) 2
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod Q) := by
  have hb : ∫⁻ q, ‖X q.1.toNNReal q.2‖ₑ ^ 2 ∂((volume.restrict (Set.Icc (0 : ℝ) t)).prod Q)
      < ⊤ := by
    rw [lintegral_prod _ ((prog_aesm hX Q t).enorm.pow_const 2)]
    calc _ ≤ ∫⁻ s, (⨆ r ≤ T, ∫⁻ ω, ‖X r ω‖ₑ ^ 2 ∂Q) ∂(volume.restrict (Set.Icc (0 : ℝ) t)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact le_iSup₂ (f := fun r (_ : r ≤ T) => ∫⁻ ω, ‖X r ω‖ₑ ^ 2 ∂Q) s.toNNReal
            (Real.toNNReal_le_iff_le_coe.2 (hs.2.trans (by exact_mod_cast ht)))
      _ < ⊤ := by
          rw [lintegral_const]
          exact ENNReal.mul_lt_top hm (by simp)
  exact memLp2_of_lintegral (prog_aesm hX Q t) hb

theorem prog_det {𝓕 : Filtration ℝ≥0 mΩ} {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    IsStronglyProgressive 𝓕 (fun s (_ : Ω) => f s) := fun i =>
  (hf.comp (measurable_subtype_coe.comp measurable_fst)).stronglyMeasurable

theorem prog_unit {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (h : IsStronglyProgressive 𝓕 (fun t ω (_ : Unit) => X t ω)) :
    IsStronglyProgressive 𝓕 X := fun i =>
  (continuous_apply ()).comp_stronglyMeasurable (h _)

/-- Multiplying an `L2F` process by a bounded measurable deterministic function. -/
theorem L2F_bdd_mul {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {a : ℝ≥0 → ℝ}
    (ha : Measurable a) {K : ℝ} (hK : ∀ t ≤ T, |a t| ≤ K) {X : ℝ≥0 → Ω → ℝ}
    (hX : L2F 𝓕 P T X) : L2F 𝓕 P T (fun s ω => a s * X s ω) := by
  refine ⟨(prog_det ha).mul hX.1, ?_⟩
  refine lt_of_le_of_lt (b := ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
    ENNReal.ofReal (K ^ 2) * ‖X s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P) ?_ ?_
  · refine lintegral_mono fun ω => ?_
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hs.2
    have h1 : |a s.toNNReal| ≤ K := hK _ hsT
    rw [enorm_mul, mul_pow]
    gcongr
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) h1 2)
  · simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hX.2

variable (M : Market Ω)

theorem F_prog (hM : M.Standing) : IsStronglyProgressive M.filt M.F :=
  prog_unit hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ts_L2F (hM : M.Standing) {θ : ℝ≥0 → Ω → ℝ} (hθ : M.IsTradingStrategy θ) :
    L2F M.filt M.P M.T (fun s ω => θ s ω * M.F s ω) :=
  ⟨hθ.1.mul (F_prog M hM), hθ.2⟩

theorem drift_L2F (hM : M.Standing) {θ : ℝ≥0 → Ω → ℝ} (hθ : M.IsTradingStrategy θ) :
    L2F M.filt M.P M.T (fun s ω => θ s ω * M.m s * M.F s ω) := by
  have hL := ts_L2F M hM hθ
  obtain ⟨_, _, _, _, hm, _, _, ⟨K, hK⟩, _⟩ := hM
  have := L2F_bdd_mul hm (K := K) (fun t ht => (hK t ht).2.2.1) hL
  have e : (fun s ω => θ s ω * M.m s * M.F s ω) = fun s ω => M.m s * (θ s ω * M.F s ω) := by
    funext s ω; ring
  rw [e]; exact this

theorem gain_semimart (hM : M.Standing) {θ G : ℝ≥0 → Ω → ℝ} (hθ : M.IsTradingStrategy θ)
    (hG : M.IsGain θ G) :
    IsSemimart (brownianFiltration M.hBE) M.P M.T M.BE G (fun _ => 0)
      (fun s ω => θ s ω * M.m s * M.F s ω)
      (fun j s ω => θ s ω * M.v s * M.F s ω * M.xiLoad j s) := by
  have := hM.1
  exact semimart_of_itoProcess M.hBE hG (fun _ => drift_L2F M hM hθ) ()

theorem one_semimart {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}
    {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0} :
    IsSemimart 𝓕 P T B (fun _ _ => 1) (fun _ => 1) (fun _ _ => 0) (fun _ _ _ => 0) := by
  refine ⟨isStronglyProgressive_const _ _, memLp_const 1, ⟨isStronglyProgressive_const _ _, by simp⟩,
    fun _ => ⟨isStronglyProgressive_const _ _, by simp⟩, fun _ _ _ => 0, fun _ => ito_zero, ?_⟩
  intro t _
  exact Eventually.of_forall fun ω => by simp

end DuffieHedge.Optimal.MG

namespace DuffieHedge.Optimal.MG

open Peng1990.SMP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (M : Market Ω)

theorem setIntegral_Icc_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ s in Set.Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ), f s = 0 := by
  have : (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ)) = 0 := by
    rw [Measure.restrict_eq_zero]; simp
  rw [this, integral_zero_measure]

/-- `E[G_t] = E ∫₀ᵗ θ m F ds` for a gain `G` of a trading strategy `θ`. -/
theorem expect_gain (hM : M.Standing) {θ G : ℝ≥0 → Ω → ℝ} (hθ : M.IsTradingStrategy θ)
    (hG : M.IsGain θ G) {t : ℝ≥0} (ht : t ≤ M.T) :
    ∫ ω, G t ω ∂M.P = ∫ ω, ∫ s in Set.Icc (0 : ℝ) t,
      θ s.toNNReal ω * M.m s.toNNReal * M.F s.toNNReal ω ∂volume ∂M.P := by
  have := hM.1
  have h := semimart_expect_mul M.hBE (gain_semimart M hM hθ hG) one_semimart ht
  simpa using h

theorem drift_int (hM : M.Standing) {θ : ℝ≥0 → Ω → ℝ} (hθ : M.IsTradingStrategy θ)
    {t : ℝ≥0} (ht : t ≤ M.T) :
    Integrable (fun q : ℝ × Ω => θ q.1.toNNReal q.2 * M.m q.1.toNNReal * M.F q.1.toNNReal q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod M.P) := by
  have := hM.1
  exact (L2F_memLp2 (drift_L2F M hM hθ) ht).integrable one_le_two

theorem tsF_int (hM : M.Standing) {θ : ℝ≥0 → Ω → ℝ} (hθ : M.IsTradingStrategy θ)
    {t : ℝ≥0} (ht : t ≤ M.T) :
    Integrable (fun q : ℝ × Ω => θ q.1.toNNReal q.2 * M.F q.1.toNNReal q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod M.P) := by
  have := hM.1
  exact (L2F_memLp2 (ts_L2F M hM hθ) ht).integrable one_le_two

theorem inner_drift (θ : ℝ≥0 → Ω → ℝ) (s : ℝ) :
    ∫ ω, θ s.toNNReal ω * M.m s.toNNReal * M.F s.toNNReal ω ∂M.P
      = M.m s.toNNReal * ∫ ω, θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P := by
  rw [← integral_const_mul]
  congr 1; funext ω; ring

theorem mean_G_main (hM : M.Standing)
    (θ G : ℝ≥0 → Ω → ℝ) (hθ : M.IsTradingStrategy θ) (hG : M.IsGain θ G)
    (Gbar : ℝ≥0 → ℝ) (hGbar : ∀ t, Gbar t = ∫ ω, G t ω ∂M.P) :
    (∀ t ≤ M.T, Integrable (G t) M.P) ∧
    (∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) M.T)),
      Integrable (fun ω => θ s.toNNReal ω * M.F s.toNNReal ω) M.P) ∧
    IntegrableOn (fun s : ℝ =>
        M.m s.toNNReal * ∫ ω, θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P)
      (Set.Icc (0 : ℝ) M.T) ∧
    ∀ t ≤ M.T, Gbar t = Gbar 0 + ∫ s in Set.Icc (0 : ℝ) t,
        M.m s.toNNReal * ∫ ω, θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P := by
  have := hM.1
  have hS := gain_semimart M hM hθ hG
  refine ⟨fun t ht => (semimart_memLp M.hBE hS ht).integrable one_le_two, ?_, ?_, ?_⟩
  · exact (tsF_int M hM hθ le_rfl).prod_right_ae
  · have := (drift_int M hM hθ le_rfl).integral_prod_left
    refine this.congr (Eventually.of_forall fun s => ?_)
    exact inner_drift M θ s
  · have key : ∀ t ≤ M.T, Gbar t = ∫ s in Set.Icc (0 : ℝ) t,
        M.m s.toNNReal * ∫ ω, θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P := by
      intro t ht
      rw [hGbar, expect_gain M hM hθ hG ht]
      rw [← integral_integral_swap (f := fun (s : ℝ) (ω : Ω) =>
        θ s.toNNReal ω * M.m s.toNNReal * M.F s.toNNReal ω) (drift_int M hM hθ ht)]
      exact setIntegral_congr_fun measurableSet_Icc fun s _ => inner_drift M θ s
    intro t ht
    rw [key t ht, key 0 bot_le, setIntegral_Icc_zero, zero_add]

end DuffieHedge.Optimal.MG

open DuffieHedge.Optimal

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω) (hM : M.Standing)
    (θ G : ℝ≥0 → Ω → ℝ) (hθ : M.IsTradingStrategy θ) (hG : M.IsGain θ G)
    (Gbar : ℝ≥0 → ℝ) (hGbar : ∀ t, Gbar t = ∫ ω, G t ω ∂M.P) :
    (∀ t ≤ M.T, Integrable (G t) M.P) ∧
    (∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) M.T)),
      Integrable (fun ω => θ s.toNNReal ω * M.F s.toNNReal ω) M.P) ∧
    IntegrableOn (fun s : ℝ =>
        M.m s.toNNReal * ∫ ω, θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P)
      (Set.Icc (0 : ℝ) M.T) ∧
    ∀ t ≤ M.T, Gbar t = Gbar 0 + ∫ s in Set.Icc (0 : ℝ) t,
        M.m s.toNNReal * ∫ ω, θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P :=
  DuffieHedge.Optimal.MG.mean_G_main M hM θ G hθ hG Gbar hGbar
