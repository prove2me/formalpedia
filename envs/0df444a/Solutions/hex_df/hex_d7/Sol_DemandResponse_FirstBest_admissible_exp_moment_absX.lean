-- Prove2me | solution 1 for DemandResponse.FirstBest.admissible_exp_moment_absX
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:02:17.306132+00:00
-- url     : https://prove2.me/submissions/38c55df7-2a43-4296-9582-2170d5ef27eb

import Mathlib
import Definitions.hex_8a.hex_aa.Def_DRF_MartingaleData
import Theorems.hex_30.hex_06.Thm_DRF_MD_lexp_le
import Definitions.hex_78.hex_14.Def_DemandResponse_FirstBest_Model
import Definitions.hex_62.hex_b9.Def_DemandResponse_FirstBest_ClosedForm

section Pack_Glue
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DemandResponse.FirstBest
namespace FBX
variable {N d : ℕ}
section helpers
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
theorem prog_comp {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {u : Set.Icc (0 : ℝ) T → Ω → β} (hu : IsStronglyProgressive 𝓕 u) {g : ℝ × β → ℝ}
    (hg : Measurable g) :
    IsStronglyProgressive 𝓕 (fun t ω => g ((t : ℝ), u t ω)) := by
  intro i
  have h1 := (hu i).measurable
  exact (hg.comp ((measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
    h1)).stronglyMeasurable
theorem prog_det {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β]
    {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {g : ℝ → β} (hg : Measurable g) :
    IsStronglyProgressive 𝓕 (fun t (_ : Ω) => g (t : ℝ)) := by
  intro i
  exact (hg.comp (measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)))
    |>.stronglyMeasurable
theorem prog_section {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    (hT : 0 ≤ T)
    {u : Set.Icc (0 : ℝ) T → Ω → β} (hu : IsStronglyProgressive 𝓕 u) (ω : Ω) :
    Measurable (fun s : ℝ => u (Set.projIcc 0 T hT s) ω) := by
  have h1 := (hu ⟨T, hT, le_rfl⟩).measurable
  have h3 : Measurable (fun p : Set.Iic (⟨T, hT, le_rfl⟩ : Set.Icc (0 : ℝ) T) => u p ω) :=
    h1.comp measurable_prodMk_right
  have h2 : Measurable (fun s : ℝ =>
      (⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).2.2⟩ : Set.Iic (⟨T, hT, le_rfl⟩ :
        Set.Icc (0 : ℝ) T))) := by
    refine Measurable.subtype_mk ?_
    exact (continuous_projIcc).measurable
  exact h3.comp h2
theorem ii_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ s, |f s| ≤ B) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := B)).mono_fun hf.aestronglyMeasurable
    (ae_of_all _ fun s => ?_)
  simp only [Real.norm_eq_abs]
  exact (hb s).trans (le_abs_self B)
end helpers
theorem sigSq_nonneg (P : Params N d) {b : Fin d → ℝ} (hb : b ∈ effortB P) :
    0 ≤ sigSq P b := by
  unfold sigSq
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (le_trans P.hε.le (hb j).1)
theorem sigSq_le (P : Params N d) {b : Fin d → ℝ} (hb : b ∈ effortB P) :
    sigSq P b ≤ ∑ j, P.σ j ^ 2 := by
  unfold sigSq
  exact Finset.sum_le_sum fun j _ => by
    have := (hb j).2
    nlinarith [sq_nonneg (P.σ j)]
theorem sum_alpha_abs (P : Params N d) {a : Fin N → ℝ} (ha : a ∈ effortA P) :
    |∑ i, a i| ≤ ∑ i, P.μ i * P.Amax := by
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (ha i).1)]
  exact Finset.sum_le_sum fun i _ => (ha i).2
theorem measurable_sigSq (P : Params N d) :
    Measurable (fun b : Fin d → ℝ => sigSq P b) := by
  unfold sigSq; fun_prop
theorem X_cont (P : Params N d) (ω : Path P) : Continuous (fun t : Time P => X P t ω) :=
  (show C(Set.Icc (0 : ℝ) P.T, ℝ) from ω).continuous
theorem X_meas (P : Params N d) (t : Time P) : Measurable (X P t) :=
  measurable_iff_comap_le.2 (le_iSup (fun t : Time P =>
    MeasurableSpace.comap (X P t) (inferInstance : MeasurableSpace ℝ)) t)
theorem X_meas_filt (P : Params N d) (t : Time P) : Measurable[filt P t] (X P t) :=
  measurable_iff_comap_le.2 (le_iSup₂ (f := fun (s : Time P) (_ : s ≤ t) =>
    MeasurableSpace.comap (X P s) (inferInstance : MeasurableSpace ℝ)) t le_rfl)
theorem Xr_cont (P : Params N d) (ω : Path P) : Continuous (fun s : ℝ => Xr P s ω) :=
  (X_cont P ω).comp continuous_projIcc
theorem alpha_section_meas (P : Params N d) (ν : Control P) (ω : Path P) :
    Measurable (fun s : ℝ => ∑ i, ν.αr s ω i) :=
  prog_section (𝓕 := filt P) P.hT.le
    (prog_comp (g := fun x : ℝ × (Fin N → ℝ) => ∑ i, x.2 i) ν.α_prog (by fun_prop)) ω
theorem alpha_ii (P : Params N d) (ν : Control P) (ω : Path P) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => ∑ i, ν.αr s ω i) volume a b :=
  ii_of_bdd (alpha_section_meas P ν ω) (fun s => sum_alpha_abs P (ν.α_mem _ _)) a b
theorem driftInt_cont (P : Params N d) (ν : Control P) (ω : Path P) :
    Continuous (fun t : ℝ => driftInt P ν t ω) :=
  intervalIntegral.continuous_primitive (alpha_ii P ν ω) 0
noncomputable def Mc (P : Params N d) (ν : Control P) (t : Time P) (ω : Path P) : ℝ :=
  X P t ω - P.X₀ + driftInt P ν t ω
theorem Mc_cont (P : Params N d) (ν : Control P) (ω : Path P) :
    Continuous (fun t : Time P => Mc P ν t ω) :=
  ((X_cont P ω).sub continuous_const).add ((driftInt_cont P ν ω).comp continuous_subtype_val)
noncomputable def mdOf (P : Params N d) (ν : Control P) (Q : Measure (Path P))
    (h : Admissible P ν Q) : DRF.MD P.T (filt P) Q where
  hT := P.hT
  M := Mc P ν
  a := fun t ω => sigSq P (ν.β t ω)
  S := ∑ j, P.σ j ^ 2
  cont := Mc_cont P ν
  a_nonneg := fun t ω => sigSq_nonneg P (ν.β_mem t ω)
  a_le := fun t ω => sigSq_le P (ν.β_mem t ω)
  a_prog := prog_comp (g := fun x : ℝ × (Fin d → ℝ) => sigSq P x.2) ν.β_prog
    ((measurable_sigSq P).comp measurable_snd)
  mart := h.mart_drift
  mart2 := h.mart_qv
@[simp] theorem mdOf_M (P : Params N d) (ν : Control P) (Q : Measure (Path P))
    (h : Admissible P ν Q) (t : Time P) (ω : Path P) :
    (mdOf P ν Q h).M t ω = X P t ω - P.X₀ + driftInt P ν t ω := rfl
@[simp] theorem mdOf_a (P : Params N d) (ν : Control P) (Q : Measure (Path P))
    (h : Admissible P ν Q) (t : Time P) (ω : Path P) :
    (mdOf P ν Q h).a t ω = sigSq P (ν.β t ω) := rfl
@[simp] theorem mdOf_S (P : Params N d) (ν : Control P) (Q : Measure (Path P))
    (h : Admissible P ν Q) : (mdOf P ν Q h).S = ∑ j, P.σ j ^ 2 := rfl
theorem mdOf_pr (P : Params N d) (ν : Control P) (Q : Measure (Path P))
    (h : Admissible P ν Q) (s : ℝ) : (mdOf P ν Q h).pr s = Set.projIcc 0 P.T P.hT.le s := rfl
theorem mdOf_t0 (P : Params N d) (ν : Control P) (Q : Measure (Path P))
    (h : Admissible P ν Q) : (mdOf P ν Q h).t0 = t0 P := rfl
noncomputable def cellIdx (T : ℝ) (n : ℕ) (t : ℝ) : ℕ := ⌈t * 2 ^ n / T⌉₊ - 1
theorem measurable_cellIdx (T : ℝ) (n : ℕ) : Measurable (cellIdx T n) := by
  unfold cellIdx
  exact (measurable_from_nat (f := fun k : ℕ => k - 1)).comp
    (Measurable.nat_ceil (by fun_prop))
noncomputable def stepControl (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ)
    (b : ℕ → Fin d → ℝ) (ha : ∀ k, a k ∈ effortA P) (hb : ∀ k, b k ∈ effortB P) :
    Control P where
  α t _ := a (cellIdx P.T n t)
  β t _ := b (cellIdx P.T n t)
  α_mem _ _ := ha _
  β_mem _ _ := hb _
  α_prog := prog_det (g := fun t => a (cellIdx P.T n t))
    ((measurable_from_nat (f := a)).comp (measurable_cellIdx P.T n))
  β_prog := prog_det (g := fun t => b (cellIdx P.T n t))
    ((measurable_from_nat (f := b)).comp (measurable_cellIdx P.T n))
noncomputable def gam (P : Params N d) (s : ℝ) : ℝ :=
  -P.h - rho P * delta P ^ 2 * (P.T - s) ^ 2
noncomputable def gfun (P : Params N d) (s : ℝ) (a : Fin N → ℝ) (b : Fin d → ℝ) : ℝ :=
  delta P * (P.T - s) * (∑ i, a i) + cost P a b + P.h / 2 * sigSq P b +
    rho P * delta P ^ 2 * (P.T - s) ^ 2 / 2 * sigSq P b
end FBX
end DemandResponse.FirstBest
end Pack_Glue

section Pack_ExpBound
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DRF
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
namespace MD
variable {T : ℝ} {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ} {Q : Measure Ω}
theorem expbound [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (t : Set.Icc (0 : ℝ) T) (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * (D.M t ω - D.M D.t0 ω))) ∂Q ≤
      ENNReal.ofReal (Real.exp (c ^ 2 / 2 * D.S * t)) := by
  have h := lexp_le D D.t0 t (by
    show (0:ℝ) ≤ (t:ℝ)
    exact t.2.1) c Set.univ MeasurableSet.univ
  rw [Measure.restrict_univ, measure_univ] at h
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (c * (D.M t ω - D.M D.t0 ω))) ≤
      ENNReal.ofReal (Real.exp (c ^ 2 / 2 * D.S * t)) *
        ENNReal.ofReal (Real.exp (c * (D.M t ω - D.M D.t0 ω) -
          c ^ 2 / 2 * (D.A t ω - D.A D.t0 ω))) := by
    intro ω
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    have hl := lexp_A_lip D ω (show ((D.t0 : Set.Icc (0:ℝ) T) : ℝ) ≤ (t : ℝ) from t.2.1)
    have h0 : ((D.t0 : Set.Icc (0:ℝ) T) : ℝ) = 0 := rfl
    rw [h0] at hl ⊢
    have hc : 0 ≤ c ^ 2 / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hl hc]
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (c * (D.M t ω - D.M D.t0 ω))) ∂Q
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (c ^ 2 / 2 * D.S * t)) *
        ENNReal.ofReal (Real.exp (c * (D.M t ω - D.M D.t0 ω) -
          c ^ 2 / 2 * (D.A t ω - D.A D.t0 ω))) ∂Q := lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp (c ^ 2 / 2 * D.S * t)) * ∫⁻ ω,
        ENNReal.ofReal (Real.exp (c * (D.M t ω - D.M D.t0 ω) -
          c ^ 2 / 2 * (D.A t ω - D.A D.t0 ω))) ∂Q := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (c ^ 2 / 2 * D.S * t)) * 1 := by gcongr
    _ = _ := mul_one _
end MD
end DRF
end Pack_ExpBound

section Pack_ExpMoment
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DemandResponse.FirstBest
namespace FBX
variable {N d : ℕ}
noncomputable def emoB0 (P : Params N d) : ℝ := |P.X₀| + P.T * ∑ i, P.μ i * P.Amax
theorem emo_C_nonneg (P : Params N d) : 0 ≤ ∑ i, P.μ i * P.Amax :=
  Finset.sum_nonneg fun i _ => (mul_pos (P.hμ i) P.hAmax).le
theorem emo_drift_bd (P : Params N d) (ν : Control P) (ω : Path P) (u : ℝ) (hu0 : 0 ≤ u)
    (huT : u ≤ P.T) : |driftInt P ν u ω| ≤ P.T * ∑ i, P.μ i * P.Amax := by
  unfold driftInt
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := u) (C := ∑ i, P.μ i * P.Amax) (f := fun s => ∑ i, ν.αr s ω i)
    (fun x _ => by
      rw [Real.norm_eq_abs]
      exact sum_alpha_abs P (ν.α_mem _ _))
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hu0] at h
  calc _ ≤ _ := h
    _ ≤ (∑ i, P.μ i * P.Amax) * P.T := mul_le_mul_of_nonneg_left huT (emo_C_nonneg P)
    _ = _ := mul_comm _ _
theorem emo_path_bd (P : Params N d) (ν : Control P) (ω : Path P) (h0 : X P (t0 P) ω = P.X₀)
    (s : ℝ) : |Xr P s ω| ≤ emoB0 P +
      |Mc P ν (Set.projIcc 0 P.T P.hT.le s) ω - Mc P ν (t0 P) ω| := by
  have hD0 : driftInt P ν ((t0 P : Time P) : ℝ) ω = 0 := by
    show (∫ s in (0 : ℝ)..0, ∑ i, ν.αr s ω i) = 0
    exact intervalIntegral.integral_same
  have hD := emo_drift_bd P ν ω ((Set.projIcc 0 P.T P.hT.le s : Time P) : ℝ)
    (Set.projIcc 0 P.T P.hT.le s).2.1 (Set.projIcc 0 P.T P.hT.le s).2.2
  have hX : Xr P s ω = X P (Set.projIcc 0 P.T P.hT.le s) ω := rfl
  unfold Mc
  rw [hD0, h0, hX]
  unfold emoB0
  set D := driftInt P ν ((Set.projIcc 0 P.T P.hT.le s : Time P) : ℝ) ω
  set x := X P (Set.projIcc 0 P.T P.hT.le s) ω
  have e : x = P.X₀ + (x - P.X₀ + D - (P.X₀ - P.X₀ + 0)) - D := by ring
  calc |x| = |P.X₀ + (x - P.X₀ + D - (P.X₀ - P.X₀ + 0)) - D| := by rw [← e]
    _ ≤ |P.X₀| + |x - P.X₀ + D - (P.X₀ - P.X₀ + 0)| + |D| := by
        have := abs_sub (P.X₀ + (x - P.X₀ + D - (P.X₀ - P.X₀ + 0))) D
        have := abs_add_le P.X₀ (x - P.X₀ + D - (P.X₀ - P.X₀ + 0))
        linarith
    _ ≤ _ := by linarith
theorem emo_fixed (P : Params N d) (ν : Control P) (Q : Measure (Path P)) (h : Admissible P ν Q)
    (a : ℝ) (ha : 0 ≤ a) (s : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * |Xr P s ω|)) ∂Q ≤
      ENNReal.ofReal (Real.exp (a * emoB0 P)) *
        (2 * ENNReal.ofReal (Real.exp (a ^ 2 / 2 * (∑ j, P.σ j ^ 2) * P.T))) := by
  have := h.isProb
  set D := mdOf P ν Q h with hDdef
  set t : Time P := Set.projIcc 0 P.T P.hT.le s
  have hM : ∀ u : Time P, Measurable (D.M u) := fun u => ((D.mart.1 u).mono ((filt P).le u)).measurable
  have hpt : ∀ᵐ ω ∂Q, ENNReal.ofReal (Real.exp (a * |Xr P s ω|)) ≤
      ENNReal.ofReal (Real.exp (a * emoB0 P)) *
        (ENNReal.ofReal (Real.exp (a * (D.M t ω - D.M D.t0 ω))) +
          ENNReal.ofReal (Real.exp ((-a) * (D.M t ω - D.M D.t0 ω)))) := by
    filter_upwards [h.init] with ω h0
    have hb := emo_path_bd P ν ω h0 s
    have hMe : D.M t ω - D.M D.t0 ω = Mc P ν t ω - Mc P ν (t0 P) ω := rfl
    rw [hMe, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    set y := Mc P ν t ω - Mc P ν (t0 P) ω
    have h1 : Real.exp (a * |Xr P s ω|) ≤ Real.exp (a * emoB0 P) * Real.exp (a * |y|) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
    have h2 : Real.exp (a * |y|) ≤ Real.exp (a * y) + Real.exp ((-a) * y) := by
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]; linarith [Real.exp_pos ((-a) * y)]
      · rw [abs_of_nonpos hy]
        have : a * -y = (-a) * y := by ring
        rw [this]; linarith [Real.exp_pos (a * y)]
    calc _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hmeas : Measurable fun ω => ENNReal.ofReal (Real.exp (a * (D.M t ω - D.M D.t0 ω))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ((hM t).sub (hM D.t0))))
  have hT' : ∀ c : ℝ, ENNReal.ofReal (Real.exp (c ^ 2 / 2 * D.S * t)) ≤
      ENNReal.ofReal (Real.exp (a ^ 2 / 2 * (∑ j, P.σ j ^ 2) * P.T)) ∨ c ^ 2 ≠ a ^ 2 := by
    intro c
    by_cases hc : c ^ 2 = a ^ 2
    · left
      rw [hc]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.2
      have hS : 0 ≤ D.S := by
        show 0 ≤ ∑ j, P.σ j ^ 2
        exact Finset.sum_nonneg fun j _ => sq_nonneg _
      have : ((t : Time P) : ℝ) ≤ P.T := t.2.2
      have h3 : 0 ≤ a ^ 2 / 2 * D.S := by positivity
      exact mul_le_mul_of_nonneg_left this h3
    · right; exact hc
  have e1 := DRF.MD.expbound D t a
  have e2 := DRF.MD.expbound D t (-a)
  have b1 := (hT' a).resolve_right (by simp)
  have b2 := (hT' (-a)).resolve_right (by simp)
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (a * emoB0 P)) *
        (ENNReal.ofReal (Real.exp (a * (D.M t ω - D.M D.t0 ω))) +
          ENNReal.ofReal (Real.exp ((-a) * (D.M t ω - D.M D.t0 ω)))) ∂Q := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (Real.exp (a * emoB0 P)) *
        ((∫⁻ ω, ENNReal.ofReal (Real.exp (a * (D.M t ω - D.M D.t0 ω))) ∂Q) +
          ∫⁻ ω, ENNReal.ofReal (Real.exp ((-a) * (D.M t ω - D.M D.t0 ω))) ∂Q) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmeas]
    _ ≤ _ := by
        gcongr
        rw [two_mul]
        exact add_le_add (e1.trans b1) (e2.trans b2)
theorem emo_jensen {T : ℝ} (hT : 0 < T) (g : ℝ → ℝ) (hg : Continuous g) (c : ℝ) :
    ENNReal.ofReal (Real.exp (c * ∫ s in (0 : ℝ)..T, g s)) ≤
      ENNReal.ofReal T⁻¹ * ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (Real.exp (c * T * g s)) := by
  have hf : Continuous fun s => c * T * g s := continuous_const.mul hg
  have hfi : IntegrableOn (fun s => c * T * g s) (Set.Ioc 0 T) volume :=
    (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hgi : IntegrableOn (Real.exp ∘ fun s => c * T * g s) (Set.Ioc 0 T) volume :=
    ((Real.continuous_exp.comp hf).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hvol : volume (Set.Ioc (0 : ℝ) T) = ENNReal.ofReal T := by
    rw [Real.volume_Ioc, sub_zero]
  have hJ := ConvexOn.map_set_average_le (μ := volume) (t := Set.Ioc (0 : ℝ) T)
    (s := Set.univ) (f := fun s => c * T * g s) convexOn_exp Real.continuous_exp.continuousOn
    isClosed_univ (by rw [hvol]; simpa using hT) (by rw [hvol]; exact ENNReal.ofReal_ne_top)
    (Eventually.of_forall fun _ => Set.mem_univ _) hfi hgi
  have hreal : volume.real (Set.Ioc (0 : ℝ) T) = T := by
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal hT.le]
  rw [setAverage_eq, setAverage_eq, hreal, smul_eq_mul, smul_eq_mul] at hJ
  have hav : T⁻¹ * ∫ x in Set.Ioc 0 T, c * T * g x = c * ∫ s in (0 : ℝ)..T, g s := by
    rw [intervalIntegral.integral_of_le hT.le, integral_const_mul]
    field_simp
  rw [hav] at hJ
  have hgi' : IntegrableOn (fun s => Real.exp (c * T * g s)) (Set.Ioc 0 T) volume := hgi
  rw [← ofReal_integral_eq_lintegral_ofReal hgi' (Eventually.of_forall fun _ => (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (inv_nonneg.2 hT.le)]
  exact ENNReal.ofReal_le_ofReal hJ
theorem emo_joint (P : Params N d) :
    Measurable (fun p : Path P × ℝ => Xr P p.2 p.1) := by
  have h : Measurable (Function.uncurry fun (s : ℝ) (ω : Path P) => Xr P s ω) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => Xr_cont P ω)
      (fun s => X_meas P _)
  exact h.comp measurable_swap
theorem emo_pair (P : Params N d) (ν : Control P) (Q : Measure (Path P)) (h : Admissible P ν Q)
    (c : ℝ) (hc : 0 ≤ c) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ∫ s in (0 : ℝ)..P.T, |Xr P s ω|)) ∂Q ≤
      ENNReal.ofReal P.T⁻¹ * ((ENNReal.ofReal (Real.exp (c * P.T * emoB0 P)) *
        (2 * ENNReal.ofReal (Real.exp ((c * P.T) ^ 2 / 2 * (∑ j, P.σ j ^ 2) * P.T)))) *
          ENNReal.ofReal P.T) := by
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal P.T⁻¹ *
        ∫⁻ s in Set.Ioc 0 P.T, ENNReal.ofReal (Real.exp (c * P.T * |Xr P s ω|))) ∂Q :=
        lintegral_mono fun ω => emo_jensen P.hT _ (continuous_abs.comp (Xr_cont P ω)) c
    _ = ENNReal.ofReal P.T⁻¹ * ∫⁻ ω,
        (∫⁻ s in Set.Ioc 0 P.T, ENNReal.ofReal (Real.exp (c * P.T * |Xr P s ω|))) ∂Q :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal P.T⁻¹ * ∫⁻ s in Set.Ioc 0 P.T,
        (∫⁻ ω, ENNReal.ofReal (Real.exp (c * P.T * |Xr P s ω|)) ∂Q) := by
        congr 1
        have := h.isProb
        apply lintegral_lintegral_swap
        exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (continuous_abs.measurable.comp (emo_joint P))))).aemeasurable
    _ ≤ ENNReal.ofReal P.T⁻¹ * ∫⁻ s in Set.Ioc 0 P.T,
        (ENNReal.ofReal (Real.exp (c * P.T * emoB0 P)) *
          (2 * ENNReal.ofReal (Real.exp ((c * P.T) ^ 2 / 2 * (∑ j, P.σ j ^ 2) * P.T)))) := by
        gcongr with s
        exact emo_fixed P ν Q h (c * P.T) (mul_nonneg hc P.hT.le) s
    _ = _ := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
          Real.volume_Ioc, sub_zero]
theorem expMoment (P : Params N d) (c : ℝ) :
    (⨆ (ν : Control P) (Q : Measure (Path P)) (_ : Admissible P ν Q),
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ∫ s in (0 : ℝ)..P.T, |Xr P s ω|)) ∂Q) < ⊤ := by
  set c' := max c 0
  refine lt_of_le_of_lt (iSup_le fun ν => iSup_le fun Q => iSup_le fun h =>
    (lintegral_mono fun ω => ?_).trans (emo_pair P ν Q h c' (le_max_right _ _))) ?_
  · apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    have h0 : 0 ≤ ∫ s in (0 : ℝ)..P.T, |Xr P s ω| :=
      intervalIntegral.integral_nonneg P.hT.le fun _ _ => abs_nonneg _
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) h0
  · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top))
      ENNReal.ofReal_lt_top)
end FBX
end DemandResponse.FirstBest
end Pack_ExpMoment

open MeasureTheory DemandResponse.FirstBest in
theorem solution {N d : ℕ} (P : Params N d) (c : ℝ) :
    (⨆ (ν : Control P) (Q : Measure (Path P)) (_ : Admissible P ν Q),
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ∫ s in (0 : ℝ)..P.T, |Xr P s ω|)) ∂Q) < ⊤ :=
  DemandResponse.FirstBest.FBX.expMoment P c
