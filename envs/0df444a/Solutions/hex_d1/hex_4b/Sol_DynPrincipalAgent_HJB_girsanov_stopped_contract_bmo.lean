-- Prove2me | solution 1 for DynPrincipalAgent.HJB.girsanov_stopped_contract_bmo
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T20:53:56.126489+00:00
-- url     : https://prove2.me/submissions/952a1d72-86ec-44c1-bae9-2f362a84be72

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Theorems.hex_53.hex_1f.Thm_DynPrincipalAgent_HJB_exp_bmo_unit_mean
import Theorems.hex_59.hex_66.Thm_DynPrincipalAgent_HJB_exp_bmo_energy
import Theorems.hex_7d.hex_9d.Thm_Peng1990_SMP_ito_add
import Theorems.hex_33.hex_22.Thm_Peng1990_SMP_ito_smul
import Theorems.hex_a7.hex_c5.Thm_DynPrincipalAgent_HJB_exp_bmo_mart
import Theorems.hex_68.hex_e4.Thm_DynPrincipalAgent_HJB_ito_stopped_terminal_identity

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace DynPrincipalAgent.HJB
namespace Gir

section Paths
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Joint measurability of a progressive process, read on real times in `[0, T]`. -/
lemma prog_joint {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive 𝓕 u)
    (T : ℝ≥0) :
    StronglyMeasurable (fun p : ℝ × Ω => u (min p.1.toNNReal T) p.2) := by
  have he : Measurable[borel ℝ |>.prod mΩ, Subtype.instMeasurableSpace.prod (𝓕 T)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic T), p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd.mono le_rfl (𝓕.le T)
  exact (hu T).comp_measurable he

lemma min_toNNReal {T : ℝ≥0} {r : ℝ} (hr : r ≤ T) : min r.toNNReal T = r.toNNReal :=
  min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr)

lemma path_aesm {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive 𝓕 u)
    (T : ℝ≥0) (a : ℝ) (ω : Ω) :
    AEStronglyMeasurable (fun r : ℝ => u r.toNNReal ω) (volume.restrict (Icc a T)) := by
  have h1 : StronglyMeasurable (fun r : ℝ => u (min r.toNNReal T) ω) :=
    (prog_joint hu T).comp_measurable (measurable_id.prodMk measurable_const)
  refine h1.aestronglyMeasurable.congr ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun r hr => by simp only [min_toNNReal hr.2]

/-- A progressive process with `E ∫ₐᵀ |u|² < ∞` has a.s. square-integrable paths on `[a, T]`. -/
lemma ae_lintegral_lt_top {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyProgressive 𝓕 u) (T : ℝ≥0) (a : ℝ)
    (hfin : ∫⁻ ω, ∫⁻ r in Icc a T, ‖u r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P ≠ ⊤) :
    ∀ᵐ ω ∂P, ∫⁻ r in Icc a T, ‖u r.toNNReal ω‖ₑ ^ 2 ∂volume < ⊤ := by
  have hm : Measurable (fun ω => ∫⁻ r in Icc a T, ‖u (min r.toNNReal T) ω‖ₑ ^ 2 ∂volume) := by
    have := ((prog_joint hu T).measurable.enorm.pow_const 2)
    exact (this.comp measurable_swap).lintegral_prod_right'
  have heq : ∀ ω, ∫⁻ r in Icc a T, ‖u r.toNNReal ω‖ₑ ^ 2 ∂volume =
      ∫⁻ r in Icc a T, ‖u (min r.toNNReal T) ω‖ₑ ^ 2 ∂volume := fun ω =>
    setLIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [min_toNNReal hr.2]
  simp_rw [heq] at hfin ⊢
  exact ae_lt_top hm hfin

lemma memLp_path {u : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {a : ℝ} {ω : Ω}
    (hm : AEStronglyMeasurable (fun r : ℝ => u r.toNNReal ω) (volume.restrict (Icc a T)))
    (hfin : ∫⁻ r in Icc a T, ‖u r.toNNReal ω‖ₑ ^ 2 ∂volume < ⊤) :
    MemLp (fun r : ℝ => u r.toNNReal ω) 2 (volume.restrict (Icc a T)) := by
  refine ⟨hm, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  simpa using hfin

end Paths

section Aux
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma startAt_eq {t : ℝ≥0} (u : ℝ≥0 → Ω → ℝ) {r : ℝ} (hr : (t:ℝ) ≤ r) (ω : Ω) :
    startAt t u r.toNNReal ω = u r.toNNReal ω := by
  have : t ≤ r.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal r (le_trans (NNReal.coe_nonneg t) hr)]; exact hr
  simp [startAt, this]

lemma meas_pathInt {𝓕 : Filtration ℝ≥0 mΩ} {u v : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyProgressive 𝓕 u) (hv : IsStronglyProgressive 𝓕 v) (T : ℝ≥0) (a : ℝ)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    StronglyMeasurable (fun ω => ∫ r in Icc a T, F (u r.toNNReal ω, v r.toNNReal ω)) := by
  have hj : StronglyMeasurable (fun p : ℝ × Ω =>
      F (u (min p.1.toNNReal T) p.2, v (min p.1.toNNReal T) p.2)) :=
    hF.comp_stronglyMeasurable ((prog_joint hu T).prodMk (prog_joint hv T))
  have h2 := hj.integral_prod_left' (μ := volume.restrict (Icc a T))
  convert h2 using 1
  funext ω
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  simp only [min_toNNReal hr.2]

lemma int_of_lint {P : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≠ ⊤) : Integrable f P :=
  ⟨hf, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)).2 (lt_top_iff_ne_top.2 h1)⟩

lemma int_eq_one {P : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P = 1) :
    Integrable f P ∧ ∫ ω, f ω ∂P = 1 := by
  refine ⟨int_of_lint hf h0 (by rw [h1]; exact ENNReal.one_ne_top), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hf, h1]
  simp

lemma zero_of_quad {E D : ℝ} (h : ∀ l : ℝ, l * E ≤ l ^ 2 * D) : E = 0 := by
  set L := |D| + 1 with hL
  have hLpos : 0 < L := by positivity
  have hDL : D ≤ L := by rw [hL]; linarith [le_abs_self D]
  have := h (E / (2 * L))
  have h1 : (E / (2 * L)) ^ 2 * D ≤ (E / (2 * L)) ^ 2 * L :=
    mul_le_mul_of_nonneg_left hDL (sq_nonneg _)
  have h2 : E / (2 * L) * E = 2 * ((E / (2 * L)) ^ 2 * L) := by field_simp
  have h3 : 0 ≤ (E / (2 * L)) ^ 2 * L := by positivity
  have h4 : (E / (2 * L)) ^ 2 * L = 0 := by linarith
  have h5 : (E / (2 * L)) ^ 2 = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact h
    · linarith
  have : E / (2 * L) = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h5
  rcases div_eq_zero_iff.1 this with h | h
  · exact h
  · linarith

lemma enorm_sq_le {x y K l : ℝ} (h : |x| ≤ K * |y|) :
    ‖x + l * y‖ₑ ^ 2 ≤ ENNReal.ofReal ((|K| + |l|) ^ 2) * ‖y‖ₑ ^ 2 := by
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : |x + l * y| ≤ (|K| + |l|) * |y| := by
    calc |x + l * y| ≤ |x| + |l * y| := abs_add_le _ _
      _ ≤ K * |y| + |l| * |y| := by rw [abs_mul]; linarith
      _ ≤ (|K| + |l|) * |y| := by nlinarith [le_abs_self K, abs_nonneg y]
  calc |x + l * y| ^ 2 ≤ ((|K| + |l|) * |y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = (|K| + |l|) ^ 2 * |y| ^ 2 := by ring

end Aux

theorem girsanov {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0)
    (ht : t ≤ T) (Z α J I : ℝ≥0 → Ω → ℝ) (K : ℝ)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hαZ : ∀ r : ℝ≥0, t ≤ r → r ≤ T → ∀ ω, |α r ω| ≤ K * |Z r ω|)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (startAt t Z) J)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t α) I) :
    IsProbabilityMeasure (S.P.withDensity fun ω => ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2))) ∧
    Integrable (fun ω => J T ω - J t ω - ∫ r in Icc (t : ℝ) T, Z r.toNNReal ω * α r.toNNReal ω)
      (S.P.withDensity fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2))) ∧
    ∫ ω, (J T ω - J t ω - ∫ r in Icc (t : ℝ) T, Z r.toNNReal ω * α r.toNNReal ω)
      ∂(S.P.withDensity fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2))) = 0 := by
  have := S.isProb
  set P := S.P
  have ht0 : (0:ℝ) ≤ t := NNReal.coe_nonneg t
  -- the three path functionals
  set a : Ω → ℝ := fun ω => I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2
    with ha
  set b : Ω → ℝ := fun ω => J T ω - J t ω - ∫ r in Icc (t : ℝ) T, Z r.toNNReal ω * α r.toNNReal ω
    with hb
  set c : Ω → ℝ := fun ω => (1 / 2) * ∫ r in Icc (t : ℝ) T, (Z r.toNNReal ω) ^ 2 with hc
  have hc0 : ∀ ω, 0 ≤ c ω := fun ω => mul_nonneg (by norm_num)
    (setIntegral_nonneg measurableSet_Icc fun r _ => sq_nonneg _)
  -- measurability
  have hZp := hJ.1.1
  have hαp := hI.1.1
  have hIm : ∀ s, StronglyMeasurable (I s) := fun s => (hI.2.1 s).mono ((S.filt t).le s)
  have hJm : ∀ s, StronglyMeasurable (J s) := fun s => (hJ.2.1 s).mono ((S.filt t).le s)
  have hαα : StronglyMeasurable (fun ω => ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2) := by
    have := meas_pathInt hαp hαp T t (fun p => p.1 ^ 2) (by fun_prop)
    convert this using 1; funext ω
    exact setIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [startAt_eq α hr.1]
  have hZα : StronglyMeasurable (fun ω => ∫ r in Icc (t : ℝ) T, Z r.toNNReal ω * α r.toNNReal ω) := by
    have := meas_pathInt hZp hαp T t (fun p => p.1 * p.2) (by fun_prop)
    convert this using 1; funext ω
    exact setIntegral_congr_fun measurableSet_Icc fun r hr => by
      simp only [startAt_eq α hr.1, startAt_eq Z hr.1]
  have hZZ : StronglyMeasurable (fun ω => ∫ r in Icc (t : ℝ) T, (Z r.toNNReal ω) ^ 2) := by
    have := meas_pathInt hZp hZp T t (fun p => p.1 ^ 2) (by fun_prop)
    convert this using 1; funext ω
    exact setIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [startAt_eq Z hr.1]
  have ham : StronglyMeasurable a := ((hIm T).sub (hIm t)).sub (hαα.const_mul _)
  have hbm : StronglyMeasurable b := ((hJm T).sub (hJm t)).sub hZα
  have hcm : StronglyMeasurable c := hZZ.const_mul _
  -- a.s. square integrability of the paths
  have hZfin : ∀ᵐ ω ∂P, ∫⁻ r in Icc (t:ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume < ⊤ := by
    have h1 := hZ t le_rfl ht Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ] at h1
    have h2 : ∫⁻ ω, ∫⁻ r in Icc (t:ℝ) T, ‖startAt t Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _))
        (le_trans (le_of_eq ?_) h1)
      refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      rw [startAt_eq Z hr.1]
    filter_upwards [ae_lintegral_lt_top hZp T t h2] with ω hω
    refine lt_of_le_of_lt (le_of_eq ?_) hω
    refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    rw [startAt_eq Z hr.1]
  have hpath : ∀ᵐ ω ∂P, MemLp (fun r : ℝ => Z r.toNNReal ω) 2 (volume.restrict (Icc (t:ℝ) T)) ∧
      MemLp (fun r : ℝ => α r.toNNReal ω) 2 (volume.restrict (Icc (t:ℝ) T)) := by
    filter_upwards [hZfin] with ω hω
    have hZm : AEStronglyMeasurable (fun r : ℝ => Z r.toNNReal ω) (volume.restrict (Icc (t:ℝ) T)) :=
      (path_aesm hZp T t ω).congr ((ae_restrict_iff' measurableSet_Icc).2
        (Filter.Eventually.of_forall fun r hr => startAt_eq Z hr.1 ω))
    have hαm : AEStronglyMeasurable (fun r : ℝ => α r.toNNReal ω) (volume.restrict (Icc (t:ℝ) T)) :=
      (path_aesm hαp T t ω).congr ((ae_restrict_iff' measurableSet_Icc).2
        (Filter.Eventually.of_forall fun r hr => startAt_eq α hr.1 ω))
    have hZL := memLp_path hZm hω
    refine ⟨hZL, ?_⟩
    refine (hZL.const_mul K).of_le hαm ((ae_restrict_iff' measurableSet_Icc).2
      (Filter.Eventually.of_forall fun r hr => ?_))
    have hr0 : (0:ℝ) ≤ r := le_trans ht0 hr.1
    have h1 : t ≤ r.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]; exact hr.1
    have h2 : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hr.2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact le_trans (hαZ _ h1 h2 ω) (mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _))
  -- the perturbed exponents
  have hfam : ∀ l : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (a ω + l * b ω - l ^ 2 * c ω)) ∂P = 1 := by
    intro l
    have hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
        ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω + l * Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
          ≤ ENNReal.ofReal ((|K| + |l|) ^ 2 * K) * P A := by
      intro s h1 h2 A hA
      calc ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω + l * Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
          ≤ ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T,
              ENNReal.ofReal ((|K| + |l|) ^ 2) * ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := by
            refine lintegral_mono fun ω => setLIntegral_mono' measurableSet_Icc fun r hr => ?_
            have hr0 : (0:ℝ) ≤ r := le_trans (NNReal.coe_nonneg s) hr.1
            have hs1 : t ≤ r.toNNReal := by
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]
              exact le_trans (by exact_mod_cast h1) hr.1
            exact enorm_sq_le (hαZ _ hs1 (Real.toNNReal_le_iff_le_coe.2 hr.2) ω)
        _ = ENNReal.ofReal ((|K| + |l|) ^ 2) *
              ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := by
            simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal ((|K| + |l|) ^ 2) * (ENNReal.ofReal K * P A) := by
            gcongr; exact hZ s h1 h2 A hA
        _ = ENNReal.ofReal ((|K| + |l|) ^ 2 * K) * P A := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hIl : IsItoIntegral (S.filt t) P T S.B
        (startAt t (fun s ω => α s ω + l * Z s ω)) (fun s ω => I s ω + l * J s ω) := by
      have h := Peng1990.SMP.ito_add S.meas hI (Peng1990.SMP.ito_smul hJ l)
      convert h using 1
      funext s ω
      simp only [startAt]
      split_ifs <;> simp
    have h1 := exp_bmo_unit_mean S t T ht (fun s ω => α s ω + l * Z s ω)
      (fun s ω => I s ω + l * J s ω) ((|K| + |l|) ^ 2 * K) hβ hIl
    rw [← h1]
    refine lintegral_congr_ae ?_
    filter_upwards [hpath] with ω ⟨hZL, hαL⟩
    have i1 := hαL.integrable_sq
    have i2 : Integrable (fun r : ℝ => Z r.toNNReal ω * α r.toNNReal ω)
        (volume.restrict (Icc (t:ℝ) T)) := hZL.integrable_mul hαL
    have i3 := hZL.integrable_sq
    have e1 : ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω + l * Z r.toNNReal ω) ^ 2 =
        (∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2) +
          2 * l * (∫ r in Icc (t : ℝ) T, Z r.toNNReal ω * α r.toNNReal ω) +
          l ^ 2 * ∫ r in Icc (t : ℝ) T, (Z r.toNNReal ω) ^ 2 := by
      have hf : (fun r : ℝ => (α r.toNNReal ω + l * Z r.toNNReal ω) ^ 2) = fun r =>
          ((α r.toNNReal ω) ^ 2 + (2 * l) * (Z r.toNNReal ω * α r.toNNReal ω)) +
            l ^ 2 * (Z r.toNNReal ω) ^ 2 := by funext r; ring
      have j1 : Integrable (fun r : ℝ => (α r.toNNReal ω) ^ 2 + (2 * l) *
          (Z r.toNNReal ω * α r.toNNReal ω)) (volume.restrict (Icc (t:ℝ) T)) := i1.add (i2.const_mul _)
      have j2 : Integrable (fun r : ℝ => (2 * l) * (Z r.toNNReal ω * α r.toNNReal ω))
          (volume.restrict (Icc (t:ℝ) T)) := i2.const_mul _
      have j3 : Integrable (fun r : ℝ => l ^ 2 * (Z r.toNNReal ω) ^ 2)
          (volume.restrict (Icc (t:ℝ) T)) := i3.const_mul _
      rw [hf, integral_add j1 j3, integral_add i1 j2, integral_const_mul, integral_const_mul]
    have key : a ω + l * b ω - l ^ 2 * c ω = I T ω + l * J T ω - (I t ω + l * J t ω) -
        1 / 2 * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω + l * Z r.toNNReal ω) ^ 2 := by
      rw [e1]; simp only [ha, hb, hc]; ring
    rw [key]
  -- K2: finiteness of E[e^a c]
  have hK2 := exp_bmo_energy S t T ht Z α I K hZ hJ.1 hαZ hI
  have hac_fin : ∫⁻ ω, ENNReal.ofReal (Real.exp (a ω) * c ω) ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top hK2.ne (lintegral_mono_ae ?_)
    filter_upwards [hpath] with ω ⟨hZL, _⟩
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    gcongr
    have : ∫⁻ r in Icc (t : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume =
        ENNReal.ofReal (∫ r in Icc (t : ℝ) T, (Z r.toNNReal ω) ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hZL.integrable_sq
        (Filter.Eventually.of_forall fun r => sq_nonneg _)]
      refine lintegral_congr fun r => ?_
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [this]
    apply ENNReal.ofReal_le_ofReal
    simp only [hc]
    have := setIntegral_nonneg (μ := volume) measurableSet_Icc
      (fun r (_ : r ∈ Icc (t:ℝ) T) => sq_nonneg (Z r.toNNReal ω))
    linarith
  -- integrability facts under P
  have hexpm : ∀ l : ℝ, StronglyMeasurable (fun ω => Real.exp (a ω + l * b ω - l ^ 2 * c ω)) :=
    fun l => (ham.add (hbm.const_mul l) |>.sub (hcm.const_mul _)).comp_measurable
      measurable_id |> fun h => Real.continuous_exp.comp_stronglyMeasurable h
  have hexp : ∀ l : ℝ, Integrable (fun ω => Real.exp (a ω + l * b ω - l ^ 2 * c ω)) P ∧
      ∫ ω, Real.exp (a ω + l * b ω - l ^ 2 * c ω) ∂P = 1 :=
    fun l => int_eq_one (hexpm l).aestronglyMeasurable (fun _ => (Real.exp_pos _).le) (hfam l)
  have hea : Integrable (fun ω => Real.exp (a ω)) P := by
    have := (hexp 0).1; simpa using this
  have hec : Integrable (fun ω => Real.exp (a ω) * c ω) P :=
    int_of_lint ((Real.continuous_exp.comp_stronglyMeasurable ham).mul hcm).aestronglyMeasurable
      (fun ω => mul_nonneg (Real.exp_pos _).le (hc0 ω)) hac_fin
  have heb : Integrable (fun ω => Real.exp (a ω) * b ω) P := by
    refine Integrable.mono' (((hexp 1).1.add (hexp (-1)).1).add hec)
      ((Real.continuous_exp.comp_stronglyMeasurable ham).mul hbm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    have e1 := Real.add_one_le_exp (b ω - c ω)
    have e2 := Real.add_one_le_exp (-b ω - c ω)
    have ea := Real.exp_pos (a ω)
    have q1 : Real.exp (a ω + 1 * b ω - 1 ^ 2 * c ω) = Real.exp (a ω) * Real.exp (b ω - c ω) := by
      rw [← Real.exp_add]; ring_nf
    have q2 : Real.exp (a ω + (-1) * b ω - (-1) ^ 2 * c ω) =
        Real.exp (a ω) * Real.exp (-b ω - c ω) := by
      rw [← Real.exp_add]; ring_nf
    simp only [Pi.add_apply, q1, q2, Real.norm_eq_abs, abs_mul, abs_of_pos ea]
    have hc' := hc0 ω
    rcases le_total 0 (b ω) with hb0 | hb0
    · rw [abs_of_nonneg hb0]; nlinarith [mul_le_mul_of_nonneg_left e1 ea.le,
        mul_nonneg ea.le (Real.exp_pos (-b ω - c ω)).le]
    · rw [abs_of_nonpos hb0]; nlinarith [mul_le_mul_of_nonneg_left e2 ea.le,
        mul_nonneg ea.le (Real.exp_pos (b ω - c ω)).le]
  -- the measure change
  set ρ : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (a ω)) with hρ
  have hρm : Measurable ρ := (Real.continuous_exp.comp_stronglyMeasurable ham).measurable.ennreal_ofReal
  have hρlt : ∀ᵐ ω ∂P, ρ ω < ⊤ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hρr : ∀ ω, (ρ ω).toReal = Real.exp (a ω) := fun ω => ENNReal.toReal_ofReal (Real.exp_pos _).le
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have := hfam 0; simpa using this
  · rw [integrable_withDensity_iff hρm hρlt]
    simp only [hρr]
    exact heb.congr (Filter.Eventually.of_forall fun ω => mul_comm _ _)
  · rw [integral_withDensity_eq_integral_toReal_smul hρm hρlt]
    simp only [hρr, smul_eq_mul]
    apply zero_of_quad (D := ∫ ω, Real.exp (a ω) * c ω ∂P)
    intro l
    have hle : ∫ ω, Real.exp (a ω) * (1 + l * b ω - l ^ 2 * c ω) ∂P ≤ 1 := by
      refine le_trans (integral_mono ((hea.add (heb.const_mul l)).sub (hec.const_mul (l ^ 2)) |>.congr
        (Filter.Eventually.of_forall fun ω => by simp only [Pi.add_apply, Pi.sub_apply]; ring))
        (hexp l).1 fun ω => ?_) (le_of_eq (hexp l).2)
      have := Real.add_one_le_exp (l * b ω - l ^ 2 * c ω)
      have ea := Real.exp_pos (a ω)
      calc Real.exp (a ω) * (1 + l * b ω - l ^ 2 * c ω)
          ≤ Real.exp (a ω) * Real.exp (l * b ω - l ^ 2 * c ω) := by
            apply mul_le_mul_of_nonneg_left _ ea.le; linarith
        _ = Real.exp (a ω + l * b ω - l ^ 2 * c ω) := by rw [← Real.exp_add]; ring_nf
    have h0 : ∫ ω, Real.exp (a ω) ∂P = 1 := by have := (hexp 0).2; simpa using this
    have heq : ∫ ω, Real.exp (a ω) * (1 + l * b ω - l ^ 2 * c ω) ∂P =
        ∫ ω, Real.exp (a ω) ∂P + l * ∫ ω, Real.exp (a ω) * b ω ∂P -
          l ^ 2 * ∫ ω, Real.exp (a ω) * c ω ∂P := by
      have j1 : Integrable (fun ω => Real.exp (a ω) + l * (Real.exp (a ω) * b ω)) P :=
        hea.add (heb.const_mul l)
      have j2 : Integrable (fun ω => l * (Real.exp (a ω) * b ω)) P := heb.const_mul l
      have j3 : Integrable (fun ω => l ^ 2 * (Real.exp (a ω) * c ω)) P := hec.const_mul _
      rw [show (fun ω => Real.exp (a ω) * (1 + l * b ω - l ^ 2 * c ω)) = fun ω =>
          (Real.exp (a ω) + l * (Real.exp (a ω) * b ω)) - l ^ 2 * (Real.exp (a ω) * c ω) from by
            funext ω; ring,
        integral_sub j1 j3, integral_add hea j2, integral_const_mul, integral_const_mul]
    rw [h0] at heq
    have h2 : ∫ ω, b ω * Real.exp (a ω) ∂P = ∫ ω, Real.exp (a ω) * b ω ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)
    simp only [hb] at h2 ⊢
    rw [show (fun ω => Real.exp (a ω) * (J T ω - J t ω -
        ∫ r in Icc (t : ℝ) T, Z r.toNNReal ω * α r.toNNReal ω)) = fun ω => Real.exp (a ω) * b ω from rfl]
    linarith

end Gir
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace StopY

variable {Ω : Type} [mΩ : MeasurableSpace Ω]
open Gir

lemma energy_meas {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (a s : ℝ≥0) :
    StronglyMeasurable[𝓕 s] (fun ω => ∫ r in Icc (a : ℝ) s, (G r.toNNReal ω) ^ 2) := by
  have he : Measurable[borel ℝ |>.prod (𝓕 s), Subtype.instMeasurableSpace.prod (𝓕 s)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal s, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic s),
        p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd
  have hj : StronglyMeasurable[borel ℝ |>.prod (𝓕 s)]
      (fun p : ℝ × Ω => (G (min p.1.toNNReal s) p.2) ^ 2) :=
    ((hG s).comp_measurable he).pow 2
  have hi : StronglyMeasurable[𝓕 s]
      (fun ω => ∫ r in Icc (a : ℝ) s, (G (min r.toNNReal s) ω) ^ 2) := by
    let _ : MeasurableSpace Ω := 𝓕 s
    exact StronglyMeasurable.integral_prod_left' (μ := volume.restrict (Icc (a : ℝ) s)) hj
  have heq : (fun ω => ∫ r in Icc (a : ℝ) s, (G r.toNNReal ω) ^ 2) =
      (fun ω => ∫ r in Icc (a : ℝ) s, (G (min r.toNNReal s) ω) ^ 2) :=
    funext fun ω => setIntegral_congr_fun measurableSet_Icc fun r hr => by
      simp only [min_toNNReal hr.2]
  rw [heq]; exact hi

lemma en_meas {𝓕 : Filtration ℝ≥0 mΩ} {t : ℝ≥0} {γ : ℝ≥0 → Ω → ℝ}
    (hGp : IsStronglyProgressive 𝓕 (startAt t γ)) (s : ℝ≥0) :
    StronglyMeasurable[𝓕 s] (fun ω => ∫ r in Icc (t : ℝ) s, (γ r.toNNReal ω) ^ 2) := by
  have hE := energy_meas hGp t s
  have heq : (fun ω => ∫ r in Icc (t : ℝ) s, (startAt t γ r.toNNReal ω) ^ 2) =
      fun ω => ∫ r in Icc (t : ℝ) s, (γ r.toNNReal ω) ^ 2 := by
    funext ω
    refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    have : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le (le_trans t.2 hr.1)).2 hr.1
    simp [startAt, this]
  rwa [heq] at hE

lemma min_meas_o {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω < s}) (i : ℝ≥0) :
    Measurable[𝓕 i] (fun ω => min (τ ω) i) := by
  let _ : MeasurableSpace Ω := 𝓕 i
  apply measurable_of_Iio
  intro a
  by_cases hia : i < a
  · have : (fun ω => min (τ ω) i) ⁻¹' Iio a = univ := by
      ext ω; simp only [mem_preimage, mem_Iio, mem_univ, iff_true]
      exact lt_of_le_of_lt (min_le_right _ _) hia
    rw [this]; exact MeasurableSet.univ
  · have : (fun ω => min (τ ω) i) ⁻¹' Iio a = {ω | τ ω < a} := by
      ext ω; simp only [mem_preimage, mem_Iio, mem_setOf_eq, min_lt_iff]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd h hia
      · exact Or.inl
    rw [this]; exact 𝓕.mono (not_lt.1 hia) _ (hτ a)

theorem grid_mart (S : Setting Ω) {t T : ℝ≥0} (ht : t ≤ T) (β I : ℝ≥0 → Ω → ℝ) (K : ℝ)
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I)
    {σ : Ω → ℝ≥0} (hσm : Measurable σ) (hσ : ∀ ω, t ≤ σ ω ∧ σ ω ≤ T) (hfin : (range σ).Finite)
    {A : Set Ω} (hA : MeasurableSet A)
    (hAs : ∀ s : ℝ≥0, s < T → MeasurableSet[S.filt t s] (A ∩ {ω | σ ω = s})) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P =
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I (σ ω) ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) (σ ω), (β r.toNNReal ω) ^ 2)) ∂S.P := by
  have hU : A = ⋃ s ∈ hfin.toFinset, A ∩ {ω | σ ω = s} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq, Finite.mem_toFinset, mem_range,
      exists_prop]
    exact ⟨fun h => ⟨σ ω, ⟨ω, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
  have hd : (↑hfin.toFinset : Set ℝ≥0).PairwiseDisjoint fun s => A ∩ {ω | σ ω = s} := by
    intro a _ b _ hab
    refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
    exact h1.2.symm.trans h2.2
  have hm : ∀ s ∈ hfin.toFinset, MeasurableSet (A ∩ {ω | σ ω = s}) := fun s _ =>
    hA.inter (hσm (measurableSet_singleton s))
  rw [hU, lintegral_biUnion_finset hd hm, lintegral_biUnion_finset hd hm]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨ω0, hω0⟩ := (Finite.mem_toFinset _).1 hs
  have hts : t ≤ s := hω0 ▸ (hσ ω0).1
  have hsT : s ≤ T := hω0 ▸ (hσ ω0).2
  rcases eq_or_lt_of_le hsT with h | h
  · refine setLIntegral_congr_fun (hm s hs) fun ω hω => ?_
    rw [hω.2, h]
  · rw [exp_bmo_mart S t T ht β I K hβ hI s hts hsT _ (hAs s h)]
    refine setLIntegral_congr_fun (hm s hs) fun ω hω => ?_
    rw [hω.2]

noncomputable def up (k : ℕ) (T u : ℝ≥0) : ℝ≥0 :=
  min T (((⌊(2 : ℝ≥0) ^ k * u⌋₊ : ℝ≥0) + 1) / 2 ^ k)

lemma up_gt (k : ℕ) (u : ℝ≥0) : u < (((⌊(2 : ℝ≥0) ^ k * u⌋₊ : ℝ≥0) + 1) / 2 ^ k) := by
  have h2 : (0 : ℝ≥0) < 2 ^ k := pow_pos two_pos k
  rw [lt_div_iff₀ h2, mul_comm]
  exact Nat.lt_floor_add_one _

lemma up_ge {k : ℕ} {T u : ℝ≥0} (huT : u ≤ T) : u ≤ up k T u :=
  le_min huT (up_gt k u).le

lemma up_le (k : ℕ) (T u : ℝ≥0) : up k T u ≤ T := min_le_left _ _

lemma up_le_add (k : ℕ) (T u : ℝ≥0) : up k T u ≤ u + 1 / 2 ^ k := by
  have h2 : (0 : ℝ≥0) < 2 ^ k := pow_pos two_pos k
  refine (min_le_right _ _).trans ?_
  rw [div_le_iff₀ h2, add_mul, one_div, inv_mul_cancel₀ h2.ne', mul_comm u]
  exact add_le_add (Nat.floor_le bot_le) le_rfl

lemma up_tendsto {T u : ℝ≥0} (huT : u ≤ T) : Tendsto (fun k => up k T u) atTop (𝓝 u) := by
  have h1 : Tendsto (fun k : ℕ => u + 1 / (2 : ℝ≥0) ^ k) atTop (𝓝 u) := by
    have : Tendsto (fun k : ℕ => (1 / 2 : ℝ≥0) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one bot_le (by norm_num)
    simpa [one_div, inv_pow] using tendsto_const_nhds.add this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun k => up_ge huT) (fun k => up_le_add k T u)

lemma up_meas (k : ℕ) (T : ℝ≥0) : Measurable (up k T) := by
  unfold up
  refine measurable_const.min ?_
  exact (((measurable_from_nat (f := fun n : ℕ => (n : ℝ≥0))).comp
    (measurable_const.mul measurable_id).nat_floor).add measurable_const).div_const _

lemma up_range {k : ℕ} {T u : ℝ≥0} (huT : u ≤ T) :
    up k T u ∈ (fun m : ℕ => min T (((m : ℝ≥0) + 1) / 2 ^ k)) '' Iic ⌊(2 : ℝ≥0) ^ k * T⌋₊ :=
  ⟨⌊(2 : ℝ≥0) ^ k * u⌋₊, Nat.floor_mono (mul_le_mul' le_rfl huT), rfl⟩

lemma up_eq_iff {k : ℕ} {T u s : ℝ≥0} (hs : s < T) :
    up k T u = s ↔ u < s ∧ up k T (min u s) = s := by
  constructor
  · intro h
    have hlt : up k T u < T := h ▸ hs
    have hx : up k T u = ((⌊(2 : ℝ≥0) ^ k * u⌋₊ : ℝ≥0) + 1) / 2 ^ k := by
      unfold up at hlt ⊢
      exact min_eq_right (le_of_lt (lt_of_not_ge fun h' => by rw [min_eq_left h'] at hlt; exact lt_irrefl _ hlt))
    have hus : u < s := by rw [← h, hx]; exact up_gt k u
    exact ⟨hus, by rw [min_eq_left hus.le]; exact h⟩
  · rintro ⟨h1, h2⟩
    rwa [min_eq_left h1.le] at h2

/-- The exponential density `Z_u = exp(I_u − I_t − ½∫_t^u β²)`. -/
noncomputable def Zd (β I : ℝ≥0 → Ω → ℝ) (t u : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (I u ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) u, (β r.toNNReal ω) ^ 2))

lemma Zd_meas (S : Setting Ω) {t T : ℝ≥0} {β I : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I) (s : ℝ≥0) :
    Measurable (Zd β I t s) := by
  have h1 : Measurable (I s) := ((hI.2.1 s).mono ((S.filt t).le s)).measurable
  have h2 : Measurable (I t) := ((hI.2.1 t).mono ((S.filt t).le t)).measurable
  have h3 : Measurable (fun ω => ∫ r in Icc (t : ℝ) s, (β r.toNNReal ω) ^ 2) :=
    ((en_meas hI.1.1 s).mono ((S.filt t).le s)).measurable
  exact ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp ((h1.sub h2).sub (measurable_const.mul h3)))

lemma Zd_meas_comp (S : Setting Ω) {t T : ℝ≥0} {β I : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I) {σ : Ω → ℝ≥0}
    (hσm : Measurable σ) (hfin : (range σ).Finite) :
    Measurable (fun ω => Zd β I t (σ ω) ω) := by
  have heq : (fun ω => Zd β I t (σ ω) ω) =
      fun ω => ∑ s ∈ hfin.toFinset, ({ω | σ ω = s}).indicator (Zd β I t s) ω := by
    funext ω
    rw [Finset.sum_eq_single (σ ω)]
    · rw [indicator_of_mem (show ω ∈ {ω' | σ ω' = σ ω} from rfl)]
    · intro b _ hb
      exact indicator_of_notMem (fun h => hb h.symm) _
    · intro h; exact absurd ((Finite.mem_toFinset hfin).2 (mem_range_self ω)) h
  rw [heq]
  exact Finset.measurable_sum _ fun s _ =>
    (Zd_meas S hI s).indicator (hσm (measurableSet_singleton s))

lemma Zd_cont (S : Setting Ω) {t T : ℝ≥0} (htT : t ≤ T) {β I : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I) (ω : Ω)
    (hint : IntegrableOn (fun r : ℝ => (β r.toNNReal ω) ^ 2) (Icc (t : ℝ) T))
    (hc : ContinuousOn (fun s => I s ω) (Icc t T)) :
    ContinuousOn (fun u => Zd β I t u ω) (Icc t T) := by
  have haesm : AEStronglyMeasurable (fun r : ℝ => (β r.toNNReal ω) ^ 2)
      (volume.restrict (Icc (t : ℝ) T)) := by
    have h0 := Gir.path_aesm hI.1.1 T t ω
    refine (h0.congr ?_).pow 2
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun r hr => by
      simp only [startAt]
      rw [if_pos ((Real.le_toNNReal_iff_coe_le ((NNReal.coe_nonneg t).trans hr.1)).2 hr.1)]
  have hint' : IntegrableOn (fun r : ℝ => (β r.toNNReal ω) ^ 2) (uIcc (t : ℝ) T) := by
    rw [uIcc_of_le (by exact_mod_cast htT)]; exact hint
  have hprim := intervalIntegral.continuousOn_primitive_interval hint'
  rw [uIcc_of_le (by exact_mod_cast htT)] at hprim
  have hprim' : ContinuousOn (fun s : ℝ≥0 => ∫ r in (t : ℝ)..s, (β r.toNNReal ω) ^ 2) (Icc t T) :=
    hprim.comp NNReal.continuous_coe.continuousOn fun s hs =>
      ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
  have heq : EqOn (fun s : ℝ≥0 => ∫ r in (t : ℝ)..s, (β r.toNNReal ω) ^ 2)
      (fun s : ℝ≥0 => ∫ r in Icc (t : ℝ) s, (β r.toNNReal ω) ^ 2) (Icc t T) := by
    intro s hs
    simp only
    rw [intervalIntegral.integral_of_le (by exact_mod_cast hs.1), integral_Icc_eq_integral_Ioc]
  have hc2 := hprim'.congr heq.symm
  have h3 : ContinuousOn (fun u : ℝ≥0 => I u ω - I t ω -
      (1 / 2) * ∫ r in Icc (t : ℝ) u, (β r.toNNReal ω) ^ 2) (Icc t T) :=
    (hc.sub continuousOn_const).sub (continuousOn_const.mul hc2)
  exact ENNReal.continuous_ofReal.comp_continuousOn h3.rexp

set_option warn.classDefReducibility false in
/-- The σ-algebra `𝓕_{τ+} = {A : A ∩ {τ < s} ∈ 𝓕_s ∀ s}` of an optional time. -/
def tauPlus (𝓕 : Filtration ℝ≥0 mΩ) (τ : Ω → ℝ≥0)
    (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω < s}) : MeasurableSpace Ω where
  MeasurableSet' A := ∀ s, MeasurableSet[𝓕 s] (A ∩ {ω | τ ω < s})
  measurableSet_empty s := by rw [empty_inter]; exact @MeasurableSet.empty _ (𝓕 s)
  measurableSet_compl A hA s := by
    have : Aᶜ ∩ {ω | τ ω < s} = {ω | τ ω < s} \ (A ∩ {ω | τ ω < s}) := by
      ext ω; simp only [mem_inter_iff, mem_compl_iff, mem_setOf_eq, mem_diff]; tauto
    rw [this]; exact (hτ s).diff (hA s)
  measurableSet_iUnion f hf s := by
    rw [iUnion_inter]; exact MeasurableSet.iUnion fun i => hf i s

lemma tauPlus_le {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω < s}) : tauPlus 𝓕 τ hτ ≤ mΩ := by
  intro A hA
  have : A = ⋃ n : ℕ, A ∩ {ω | τ ω < n} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq]
    exact ⟨fun h => ⟨_, h, (exists_nat_gt (τ ω)).choose_spec⟩, fun ⟨_, h, _⟩ => h⟩
  rw [this]; exact MeasurableSet.iUnion fun n => 𝓕.le n _ (hA n)

/-- A BMO energy bound gives almost surely square-integrable paths on `[t, T]`. -/
lemma path_sq_int (S : Setting Ω) {t T : ℝ≥0} (htT : t ≤ T) {β I : ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I) :
    ∀ᵐ ω ∂S.P, IntegrableOn (fun r : ℝ => (β r.toNNReal ω) ^ 2) (Icc (t : ℝ) T) := by
  have := S.isProb
  have hsa : ∀ ω, ∀ r ∈ Icc (t : ℝ) T, startAt t β r.toNNReal ω = β r.toNNReal ω := by
    intro ω r hr
    simp only [startAt]
    rw [if_pos ((Real.le_toNNReal_iff_coe_le ((NNReal.coe_nonneg t).trans hr.1)).2 hr.1)]
  have heq : ∀ ω, ∫⁻ r in Icc (t : ℝ) T, ‖startAt t β r.toNNReal ω‖ₑ ^ 2 =
      ∫⁻ r in Icc (t : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 := fun ω =>
    setLIntegral_congr_fun measurableSet_Icc fun r hr => by rw [hsa ω r hr]
  have hfin : ∫⁻ ω, ∫⁻ r in Icc (t : ℝ) T, ‖startAt t β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P ≠ ⊤ := by
    simp_rw [heq]
    have h := hβ t le_rfl htT univ MeasurableSet.univ
    rw [setLIntegral_univ, measure_univ, mul_one] at h
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  filter_upwards [ae_lintegral_lt_top hI.1.1 T t hfin] with ω hω
  have haesm := path_aesm hI.1.1 T t ω
  have haesm' : AEStronglyMeasurable (fun r : ℝ => β r.toNNReal ω)
      (volume.restrict (Icc (t : ℝ) T)) := by
    refine haesm.congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun r hr => hsa ω r hr
  refine ⟨haesm'.pow 2, ?_⟩
  rw [heq] at hω
  unfold HasFiniteIntegral
  simpa only [enorm_pow] using hω

lemma Zd_self (β I : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : Zd β I t t ω = 1 := by
  unfold Zd
  have h0 : (volume : Measure ℝ).restrict (Icc (t : ℝ) t) = 0 := by
    rw [Measure.restrict_eq_zero, Icc_self]; exact Real.volume_singleton
  rw [h0, integral_zero_measure, sub_self]
  simp

/-- Under a BMO energy bound the exponential density has unit mean. -/
lemma Zd_unit (S : Setting Ω) {t T : ℝ≥0} (ht : t ≤ T) {β I : ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I) :
    ∫⁻ ω, Zd β I t T ω ∂S.P = 1 := by
  have := S.isProb
  have h := exp_bmo_mart S t T ht β I K hβ hI t le_rfl ht univ MeasurableSet.univ
  rw [setLIntegral_univ, setLIntegral_univ] at h
  change ∫⁻ ω, Zd β I t T ω ∂S.P = ∫⁻ ω, Zd β I t t ω ∂S.P at h
  rw [h]
  simp only [Zd_self, lintegral_const, measure_univ, mul_one]

/-- **Fatou half of optional stopping.** Under a BMO energy bound (no boundedness of `β`), for
an optional time `τ ∈ [t, T]` and `A ∈ 𝓕_{τ+}`, `∫_A Z_τ ≤ ∫_A Z_T`. -/
theorem optional_le (S : Setting Ω) {t T : ℝ≥0} (ht : t ≤ T) (β I : ℝ≥0 → Ω → ℝ) {K : ℝ}
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t T))
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s})
    (hτb : ∀ ω, t ≤ τ ω ∧ τ ω ≤ T)
    {A : Set Ω} (hA : ∀ s, MeasurableSet[S.filt t s] (A ∩ {ω | τ ω < s})) :
    ∫⁻ ω in A, Zd β I t (τ ω) ω ∂S.P ≤ ∫⁻ ω in A, Zd β I t T ω ∂S.P := by
  have := S.isProb
  have hτm : Measurable τ := measurable_of_Iio fun s => (S.filt t).le s _ (hτ s)
  have hAm : MeasurableSet A := by
    have : A = A ∩ {ω | τ ω < T + 1} := by
      ext ω
      simp only [mem_inter_iff, mem_setOf_eq, iff_self_and]
      intro _; exact lt_of_le_of_lt (hτb ω).2 (lt_add_one T)
    rw [this]; exact (S.filt t).le (T + 1) _ (hA (T + 1))
  set σ : ℕ → Ω → ℝ≥0 := fun k ω => up k T (τ ω) with hσ
  have hσm : ∀ k, Measurable (σ k) := fun k => (up_meas k T).comp hτm
  have hσb : ∀ k ω, t ≤ σ k ω ∧ σ k ω ≤ T := fun k ω =>
    ⟨(hτb ω).1.trans (up_ge (hτb ω).2), up_le k T _⟩
  have hfin : ∀ k, (range (σ k)).Finite := fun k =>
    ((finite_Iic _).image _).subset (by rintro _ ⟨ω, rfl⟩; exact up_range (hτb ω).2)
  have hAs : ∀ k (B : Set Ω), (∀ s, MeasurableSet[S.filt t s] (B ∩ {ω | τ ω < s})) →
      ∀ s : ℝ≥0, s < T → MeasurableSet[S.filt t s] (B ∩ {ω | σ k ω = s}) := by
    intro k B hB s hs
    have heq : B ∩ {ω | σ k ω = s} =
        (B ∩ {ω | τ ω < s}) ∩ ((fun ω => up k T (min (τ ω) s)) ⁻¹' {s}) := by
      ext ω
      constructor
      · rintro ⟨hB, h⟩
        have h' := (up_eq_iff hs).1 h
        exact ⟨⟨hB, h'.1⟩, h'.2⟩
      · rintro ⟨⟨hB, h1⟩, h2⟩
        exact ⟨hB, (up_eq_iff hs).2 ⟨h1, h2⟩⟩
    rw [heq]
    exact (hB s).inter (((up_meas k T).comp (min_meas_o hτ s)) (measurableSet_singleton s))
  have hgrid : ∀ k, ∫⁻ ω in A, Zd β I t T ω ∂S.P = ∫⁻ ω in A, Zd β I t (σ k ω) ω ∂S.P :=
    fun k => grid_mart S ht β I K hβ hI (hσm k) (hσb k) (hfin k) hAm (hAs k A hA)
  have hlim : ∀ᵐ ω ∂S.P, Tendsto (fun k => Zd β I t (σ k ω) ω) atTop
      (𝓝 (Zd β I t (τ ω) ω)) := by
    filter_upwards [hIc, path_sq_int S ht hβ hI] with ω hc hint
    have hcw := Zd_cont S ht hI ω hint hc (τ ω) ⟨(hτb ω).1, (hτb ω).2⟩
    refine hcw.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨up_tendsto (hτb ω).2, ?_⟩)
    exact Eventually.of_forall fun k => hσb k ω
  have hconst : (fun k => ∫⁻ ω in A, Zd β I t (σ k ω) ω ∂S.P) =
      fun _ => ∫⁻ ω in A, Zd β I t T ω ∂S.P := funext fun k => (hgrid k).symm
  calc ∫⁻ ω in A, Zd β I t (τ ω) ω ∂S.P
      = ∫⁻ ω in A, liminf (fun k => Zd β I t (σ k ω) ω) atTop ∂S.P :=
        lintegral_congr_ae (ae_restrict_of_ae (hlim.mono fun ω h => h.liminf_eq.symm))
    _ ≤ liminf (fun k => ∫⁻ ω in A, Zd β I t (σ k ω) ω ∂S.P) atTop :=
        lintegral_liminf_le fun k => Zd_meas_comp S hI (hσm k) (hfin k)
    _ = ∫⁻ ω in A, Zd β I t T ω ∂S.P := by rw [hconst, liminf_const]

/-- **The Girsanov measure of a contract stopped at an optional time (BMO version).** Let `β`
satisfy the BMO energy bound `E[∫_s^T |β|² | 𝓕_s] ≤ K` on `[t, T]`, `I = ∫ β 1_{[t,T]} dB` with
a.s. continuous paths, `τ ∈ [t, T]` optional, and `H = β 1_{s ≤ τ}` on `[0, T]` with Itô integral
`Ĩ`. Then `ℙ^H` and `ℙ^β` agree on `𝓕_{τ+}`. -/
theorem girsanov_stopped_bmo {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (S : Setting Ω)
    {t : ℝ≥0} (htT : t < M.T) {β I Ĩ H : ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t β) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T))
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s})
    (hτb : ∀ ω, t ≤ τ ω ∧ τ ω ≤ M.T)
    (hH : ∀ s ≤ M.T, ∀ ω, H s ω = if s ≤ τ ω then β s ω else 0)
    (hĨ : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t H) Ĩ)
    {f : Ω → ℝ≥0∞}
    (hf : ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ s,
      MeasurableSet[S.filt t s] (f ⁻¹' B ∩ {ω | τ ω < s})) :
    ∫⁻ ω, f ω ∂(M.girsanov S t H Ĩ) = ∫⁻ ω, f ω ∂(M.girsanov S t β I) := by
  have := S.isProb
  have hle := tauPlus_le hτ
  have hf' : Measurable[tauPlus (S.filt t) τ hτ] f := fun B hB => hf B hB
  have hst := ito_stopped_terminal_identity S htT hI hIc hτ (fun ω => (hτb ω).1)
    (fun ω => (hτb ω).2) hH hĨ
  have hden : Zd H Ĩ t M.T =ᵐ[S.P] fun ω => Zd β I t (τ ω) ω := by
    filter_upwards [hst] with ω hω
    unfold Zd
    have hE : ∫ r in Icc (t : ℝ) M.T, (H r.toNNReal ω) ^ 2 =
        ∫ r in Icc (t : ℝ) (τ ω), (β r.toNNReal ω) ^ 2 := by
      have hpt : ∀ r ∈ Icc (t : ℝ) M.T, (H r.toNNReal ω) ^ 2 =
          (Icc (t : ℝ) (τ ω)).indicator (fun r => (β r.toNNReal ω) ^ 2) r := by
        intro r hr
        have hrT : r.toNNReal ≤ M.T := by rw [Real.toNNReal_le_iff_le_coe]; exact hr.2
        rw [hH _ hrT]
        by_cases hτr : r.toNNReal ≤ τ ω
        · have : r ∈ Icc (t : ℝ) (τ ω) := ⟨hr.1, (Real.toNNReal_le_iff_le_coe).1 hτr⟩
          rw [if_pos hτr, indicator_of_mem this]
        · have : r ∉ Icc (t : ℝ) (τ ω) := fun h => hτr ((Real.toNNReal_le_iff_le_coe).2 h.2)
          rw [if_neg hτr, indicator_of_notMem this]; ring
      rw [setIntegral_congr_fun measurableSet_Icc hpt, setIntegral_indicator measurableSet_Icc,
        Icc_inter_Icc, max_self, min_eq_right (by exact_mod_cast (hτb ω).2)]
    rw [hE, hω]
  have hHβ : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖H r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A := by
    intro s hts hsT A hA
    refine le_trans (lintegral_mono fun ω =>
      setLIntegral_mono' measurableSet_Icc fun r hr => ?_) (hβ s hts hsT A hA)
    have hrT : r.toNNReal ≤ M.T := by rw [Real.toNNReal_le_iff_le_coe]; exact hr.2
    rw [hH _ hrT]
    split_ifs
    · exact le_rfl
    · simp
  have hQ1 : S.P.withDensity (Zd β I t M.T) univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact Zd_unit S htT.le hβ hI
  have hQ'1 : S.P.withDensity (Zd H Ĩ t M.T) univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact Zd_unit S htT.le hHβ hĨ
  have hle' : ∀ A, MeasurableSet[tauPlus (S.filt t) τ hτ] A →
      S.P.withDensity (Zd H Ĩ t M.T) A ≤ S.P.withDensity (Zd β I t M.T) A := by
    intro A hA
    have hAm := hle _ hA
    rw [withDensity_apply _ hAm, withDensity_apply _ hAm,
      lintegral_congr_ae (ae_restrict_of_ae hden)]
    exact optional_le S htT.le β I hβ hI hIc hτ hτb hA
  have heqA : ∀ A, MeasurableSet[tauPlus (S.filt t) τ hτ] A →
      S.P.withDensity (Zd H Ĩ t M.T) A = S.P.withDensity (Zd β I t M.T) A := by
    intro A hA
    refine le_antisymm (hle' A hA) ?_
    have hAc : MeasurableSet[tauPlus (S.filt t) τ hτ] Aᶜ := hA.compl
    have h1 := measure_add_measure_compl (μ := S.P.withDensity (Zd β I t M.T)) (hle _ hA)
    have h2 := measure_add_measure_compl (μ := S.P.withDensity (Zd H Ĩ t M.T)) (hle _ hA)
    rw [hQ1] at h1
    rw [hQ'1] at h2
    have hc := hle' _ hAc
    have hfin : S.P.withDensity (Zd β I t M.T) Aᶜ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (h1 ▸ le_add_self)
    refine (ENNReal.add_le_add_iff_right hfin).1 ?_
    calc S.P.withDensity (Zd β I t M.T) A + S.P.withDensity (Zd β I t M.T) Aᶜ = 1 := h1
      _ = S.P.withDensity (Zd H Ĩ t M.T) A + S.P.withDensity (Zd H Ĩ t M.T) Aᶜ := h2.symm
      _ ≤ S.P.withDensity (Zd H Ĩ t M.T) A + S.P.withDensity (Zd β I t M.T) Aᶜ :=
        add_le_add le_rfl hc
  have htrim : (S.P.withDensity (Zd H Ĩ t M.T)).trim hle =
      (S.P.withDensity (Zd β I t M.T)).trim hle := by
    refine @Measure.ext Ω (tauPlus (S.filt t) τ hτ) _ _
      fun A (hA : MeasurableSet[tauPlus (S.filt t) τ hτ] A) => ?_
    rw [trim_measurableSet_eq hle hA, trim_measurableSet_eq hle hA]
    exact heqA A hA
  unfold Model.girsanov
  change ∫⁻ ω, f ω ∂(S.P.withDensity (Zd H Ĩ t M.T)) =
    ∫⁻ ω, f ω ∂(S.P.withDensity (Zd β I t M.T))
  rw [← lintegral_trim hle hf', ← lintegral_trim hle hf', htrim]


end StopY
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (S : Setting Ω)
    {t : ℝ≥0} (htT : t < M.T) {β I Ĩ H : ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t β) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T))
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s})
    (hτb : ∀ ω, t ≤ τ ω ∧ τ ω ≤ M.T)
    (hH : ∀ s ≤ M.T, ∀ ω, H s ω = if s ≤ τ ω then β s ω else 0)
    (hĨ : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t H) Ĩ)
    {f : Ω → ℝ≥0∞}
    (hf : ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ s,
      MeasurableSet[S.filt t s] (f ⁻¹' B ∩ {ω | τ ω < s})) :
    ∫⁻ ω, f ω ∂(M.girsanov S t H Ĩ) = ∫⁻ ω, f ω ∂(M.girsanov S t β I) :=
  DynPrincipalAgent.HJB.StopY.girsanov_stopped_bmo M S htT hβ hI hIc hτ hτb hH hĨ hf
