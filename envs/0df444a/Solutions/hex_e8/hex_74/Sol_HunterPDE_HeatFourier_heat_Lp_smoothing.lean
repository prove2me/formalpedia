-- Prove2me | solution 1 for HunterPDE.HeatFourier.heat_Lp_smoothing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T11:00:00.645459+00:00
-- url     : https://prove2.me/submissions/05273fcc-ac17-4e8e-b256-1c8f4c1d47e0

import Mathlib
import Theorems.hex_3c.hex_7f.Thm_HunterPDE_HeatFourier_heatKernel_heat_equation
import Theorems.hex_8e.hex_ae.Thm_MeasureTheory_contDiffOn_integral_of_locally_dominated
import Theorems.hex_3c.hex_4b.Thm_HunterPDE_HeatFourier_heatSolution_tendsto_Lp

open MeasureTheory Filter Topology
open scoped ENNReal

namespace HeatLpAux

variable {n : ℕ}

/-- Gaussian-type weight `exp(α|y| - β|y|²)(1+|y|)^m`. -/
noncomputable def gaussW (α β : ℝ) (m : ℕ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (α * ‖y‖ - β * ‖y‖ ^ 2) * (1 + ‖y‖) ^ m

lemma gaussW_nonneg (α β : ℝ) (m : ℕ) (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ gaussW α β m y := by
  unfold gaussW; positivity

lemma continuous_gaussW (α β : ℝ) (m : ℕ) :
    Continuous (gaussW (n := n) α β m) := by
  unfold gaussW; fun_prop

lemma gaussW_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (m : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    gaussW α β m y ≤ (m.factorial * Real.exp (1 + (α + 1) ^ 2 / (2 * β))) *
      Real.exp (-(β / 2) * ‖y‖ ^ 2) := by
  unfold gaussW
  set r := ‖y‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg y
  have h1 : (1 + r) ^ m ≤ m.factorial * Real.exp (1 + r) := by
    have := Real.pow_div_factorial_le_exp (1 + r) (show 0 ≤ 1 + r by linarith) m
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    rw [div_le_iff₀ hf] at this
    linarith
  have h2 : α * r - β * r ^ 2 + (1 + r) ≤ (1 + (α + 1) ^ 2 / (2 * β)) + (-(β / 2) * r ^ 2) := by
    have : (α + 1) * r - β / 2 * r ^ 2 ≤ (α + 1) ^ 2 / (2 * β) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (β * r - (α + 1))]
    nlinarith
  calc Real.exp (α * r - β * r ^ 2) * (1 + r) ^ m
      ≤ Real.exp (α * r - β * r ^ 2) * (m.factorial * Real.exp (1 + r)) := by gcongr
    _ = m.factorial * Real.exp (α * r - β * r ^ 2 + (1 + r)) := by
        rw [Real.exp_add (α * r - β * r ^ 2)]; ring
    _ ≤ m.factorial * Real.exp ((1 + (α + 1) ^ 2 / (2 * β)) + (-(β / 2) * r ^ 2)) := by
        gcongr
    _ = _ := by rw [Real.exp_add]; ring

lemma integrable_gauss {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) => Real.exp (-c * ‖y‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin n))
    (b := (c : ℂ)) (by simpa using hc) 0 0).norm
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [zero_mul, add_zero]
  rw [Complex.norm_exp]
  simp [← Complex.ofReal_pow]

lemma memLp_gauss {c : ℝ} (hc : 0 < c) (q : ℝ≥0∞) :
    MemLp (fun y : EuclideanSpace ℝ (Fin n) => Real.exp (-c * ‖y‖ ^ 2)) q := by
  have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) => Real.exp (-c * ‖y‖ ^ 2))
      volume := by fun_prop
  rcases eq_or_ne q 0 with rfl | hq0
  · exact memLp_zero_iff_aestronglyMeasurable.2 hmeas
  rcases eq_or_ne q ⊤ with rfl | hqt
  · refine memLp_top_of_bound hmeas 1 (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [sq_nonneg ‖y‖]
  rw [← integrable_norm_rpow_iff hmeas hq0 hqt]
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  refine (integrable_gauss (n := n) (c := c * q.toReal) (by positivity)).congr
    (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
  ring_nf

lemma memLp_gaussW {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (m : ℕ) (q : ℝ≥0∞) :
    MemLp (gaussW (n := n) α β m) q := by
  refine ((memLp_gauss (n := n) (c := β / 2) (by positivity) q).const_mul
    (m.factorial * Real.exp (1 + (α + 1) ^ 2 / (2 * β)))).of_le
    (continuous_gaussW α β m).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (gaussW_nonneg _ _ _ _),
    abs_of_nonneg (by positivity)]
  exact gaussW_le hα hβ m y

lemma tendsto_gaussW {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (m : ℕ) :
    Tendsto (gaussW (n := n) α β m) (cocompact _) (𝓝 0) := by
  have h1 : Tendsto (fun y : EuclideanSpace ℝ (Fin n) => Real.exp (-(β / 2) * ‖y‖ ^ 2))
      (cocompact _) (𝓝 0) := by
    have : Tendsto (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖) (cocompact _) atTop :=
      tendsto_norm_cocompact_atTop
    have h2 : Tendsto (fun r : ℝ => -(β / 2) * r ^ 2) atTop atBot := by
      apply Tendsto.const_mul_atTop_of_neg (by linarith)
      exact tendsto_pow_atTop (by norm_num)
    exact Real.tendsto_exp_atBot.comp (h2.comp this)
  have h3 := h1.const_mul (m.factorial * Real.exp (1 + (α + 1) ^ 2 / (2 * β)))
  rw [mul_zero] at h3
  exact squeeze_zero (fun y => gaussW_nonneg _ _ _ _) (fun y => gaussW_le hα hβ m y) h3

/-- Hölder: `gaussW · |f|` is integrable for `f ∈ Lᵖ`, `1 ≤ p`. -/
lemma integrable_gaussW_mul {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f p volume) :
    Integrable (fun y => gaussW α β m y * f y) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hg := memLp_gaussW (n := n) hα hβ m p.conjExponent
  exact (hg.integrable_mul hf)

end HeatLpAux

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace HeatLpAux
open HunterPDE.HeatFourier

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- the heat kernel as a function on `ℝⁿ × ℝ` -/
noncomputable def Kp (n : ℕ) (z : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ := heatKernel n z.1 z.2

/-- the open half space `ℝⁿ × (0,∞)` -/
def Uh (n : ℕ) : Set (EuclideanSpace ℝ (Fin n) × ℝ) := Set.univ ×ˢ Set.Ioi 0

lemma isOpen_Uh : IsOpen (Uh n) := isOpen_univ.prod isOpen_Ioi

lemma contDiffOn_Kp : ContDiffOn ℝ ∞ (Kp n) (Uh n) := (heatKernel_heat_equation n).1

/-- the change of variables `(x,t) ↦ (x/(2t), 1/(4t))` -/
noncomputable def Phi (z : EuclideanSpace ℝ (Fin n) × ℝ) : EuclideanSpace ℝ (Fin n) × ℝ :=
  ((2 * z.2)⁻¹ • z.1, (4 * z.2)⁻¹)

lemma contDiffOn_Phi : ContDiffOn ℝ ∞ (Phi (n := n)) (Uh n) := by
  have h2 : ∀ z ∈ Uh n, (2 * z.2) ≠ 0 := fun z hz => by
    have : 0 < z.2 := hz.2
    positivity
  have h4 : ∀ z ∈ Uh n, (4 * z.2) ≠ 0 := fun z hz => by
    have : 0 < z.2 := hz.2
    positivity
  unfold Phi
  refine ContDiffOn.prodMk ?_ ?_
  · have h1 : ContDiffOn ℝ ∞ (fun z : E × ℝ => (2 * z.2)⁻¹) (Uh n) :=
      ((contDiffOn_const (c := (2 : ℝ))).mul contDiffOn_snd).inv h2
    exact h1.smul contDiffOn_fst
  · exact ((contDiffOn_const (c := (4 : ℝ))).mul contDiffOn_snd).inv h4

/-- the linear form `(ξ, s) ↦ ⟨y, ξ⟩ - s |y|²` -/
noncomputable def Ly (y : EuclideanSpace ℝ (Fin n)) : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ :=
  (innerSL ℝ y).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) -
    (‖y‖ ^ 2) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ

lemma Ly_apply (y : E) (w : E × ℝ) : Ly y w = inner ℝ y w.1 - ‖y‖ ^ 2 * w.2 := by
  simp [Ly]

lemma norm_Ly_le (y : E) : ‖Ly y‖ ≤ (1 + ‖y‖) ^ 2 := by
  unfold Ly
  calc ‖(innerSL ℝ y).comp (ContinuousLinearMap.fst ℝ E ℝ) - (‖y‖ ^ 2) • ContinuousLinearMap.snd ℝ E ℝ‖
      ≤ ‖(innerSL ℝ y).comp (ContinuousLinearMap.fst ℝ E ℝ)‖ +
        ‖(‖y‖ ^ 2) • ContinuousLinearMap.snd ℝ E ℝ‖ := norm_sub_le _ _
    _ ≤ ‖y‖ * 1 + ‖y‖ ^ 2 * 1 := by
        gcongr
        · calc _ ≤ ‖innerSL ℝ y‖ * ‖ContinuousLinearMap.fst ℝ E ℝ‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖y‖ * 1 := by
                rw [innerSL_apply_norm]
                gcongr
                exact ContinuousLinearMap.norm_fst_le ℝ E ℝ
        · rw [norm_smul]
          simp only [norm_pow, norm_norm]
          gcongr
          exact ContinuousLinearMap.norm_snd_le ℝ E ℝ
    _ ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]

lemma Kp_sub_eq (y : E) (z : E × ℝ) :
    Kp n (z - (y, 0)) = Kp n z * Real.exp (Ly y (Phi z)) := by
  obtain ⟨x, t⟩ := z
  simp only [Kp, heatKernel, Prod.mk_sub_mk, sub_zero, Ly_apply, Phi]
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · field_simp
    ring

lemma norm_iteratedFDeriv_exp (i : ℕ) (s : ℝ) :
    ‖iteratedFDeriv ℝ i Real.exp s‖ = Real.exp s := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- Uniform bound for derivatives of a function smooth on `Uh n` over a compact subset. -/
lemma exists_bound_iteratedFDerivWithin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E × ℝ → F} (hh : ContDiffOn ℝ ∞ h (Uh n)) {K : Set (E × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ Uh n) (k : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ i ≤ k, ∀ z ∈ K, ‖iteratedFDerivWithin ℝ i h (Uh n) z‖ ≤ A := by
  have : ∀ i : ℕ, ∃ A, ∀ z ∈ K, ‖iteratedFDerivWithin ℝ i h (Uh n) z‖ ≤ A := fun i =>
    hK.exists_bound_of_continuousOn
      ((hh.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
        isOpen_Uh.uniqueDiffOn).mono hKU)
  choose A hA using this
  refine ⟨∑ i ∈ Finset.range (k + 1), |A i|, Finset.sum_nonneg fun i _ => abs_nonneg _,
    fun i hi z hz => ?_⟩
  calc _ ≤ A i := hA i z hz
    _ ≤ |A i| := le_abs_self _
    _ ≤ _ := Finset.single_le_sum (f := fun i => |A i|) (fun j _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))


lemma contDiffOn_LyPhi (y : E) : ContDiffOn ℝ ∞ (fun z => Ly y (Phi z)) (Uh n) :=
  (Ly y).contDiff.comp_contDiffOn contDiffOn_Phi

lemma contDiffOn_expLyPhi (y : E) :
    ContDiffOn ℝ ∞ (fun z => Real.exp (Ly y (Phi z))) (Uh n) :=
  Real.contDiff_exp.comp_contDiffOn (contDiffOn_LyPhi y)

lemma mem_Uh_of_mem_closedBall {x0 : E} {t0 : ℝ} (ht0 : 0 < t0) {z : E × ℝ}
    (hz : z ∈ Metric.closedBall (x0, t0) (min 1 (t0 / 2))) :
    ‖z.1‖ ≤ ‖x0‖ + 1 ∧ t0 / 2 ≤ z.2 ∧ z.2 ≤ 3 * t0 / 2 := by
  rw [Metric.mem_closedBall, Prod.dist_eq] at hz
  have h1 : dist z.1 x0 ≤ 1 := (le_max_left _ _).trans (hz.trans (min_le_left _ _))
  have h2 : dist z.2 t0 ≤ t0 / 2 := (le_max_right _ _).trans (hz.trans (min_le_right _ _))
  rw [Real.dist_eq, abs_le] at h2
  refine ⟨?_, by linarith, by linarith⟩
  have := norm_le_norm_add_norm_sub' z.1 x0
  rw [dist_eq_norm] at h1
  linarith

theorem kernel_deriv_bound (k : ℕ) (z0 : E × ℝ) (hz0 : z0 ∈ Uh n) :
    ∃ ε > 0, ∃ C α β : ℝ, 0 ≤ α ∧ 0 < β ∧ Metric.ball z0 ε ⊆ Uh n ∧
      ∀ z ∈ Metric.ball z0 ε, ∀ y : E,
        ‖iteratedFDeriv ℝ k (fun z => Kp n (z - (y, 0))) z‖ ≤ C * gaussW α β (2 * k) y := by
  obtain ⟨x0, t0⟩ := z0
  have ht0 : 0 < t0 := hz0.2
  set r := min 1 (t0 / 2) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  set K := Metric.closedBall (x0, t0) r with hK
  have hKU : K ⊆ Uh n := fun z hz => by
    have := mem_Uh_of_mem_closedBall ht0 hz
    exact ⟨Set.mem_univ _, show 0 < z.2 by linarith⟩
  have hKc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨A, hA0, hA⟩ := exists_bound_iteratedFDerivWithin contDiffOn_Kp hKc hKU k
  obtain ⟨M, hM0, hM⟩ := exists_bound_iteratedFDerivWithin contDiffOn_Phi hKc hKU k
  set M' := max M 1 with hM'
  have hM'1 : 1 ≤ M' := le_max_right _ _
  refine ⟨r, hr0, 2 ^ k * A * k.factorial * M' ^ k, (‖x0‖ + 1) / t0, 1 / (6 * t0),
    by positivity, by positivity, Metric.ball_subset_closedBall.trans hKU, ?_⟩
  intro z hz y
  have hzK : z ∈ K := Metric.ball_subset_closedBall hz
  have hzU : z ∈ Uh n := hKU hzK
  obtain ⟨hx, ht1, ht2⟩ := mem_Uh_of_mem_closedBall ht0 hzK
  have heq : (fun z => Kp n (z - (y, 0))) = fun z => Kp n z * Real.exp (Ly y (Phi z)) :=
    funext fun z => Kp_sub_eq y z
  rw [heq, ← iteratedFDerivWithin_of_isOpen k isOpen_Uh hzU]
  set D := M' * (1 + ‖y‖) ^ 2 with hD
  have hD1 : 1 ≤ D := by
    have : 1 ≤ (1 + ‖y‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg y])
    nlinarith
  set ex := Real.exp (Ly y (Phi z)) with hex
  -- Faa di Bruno
  have hfdb : ∀ j ≤ k, ‖iteratedFDerivWithin ℝ j (fun z => Real.exp (Ly y (Phi z))) (Uh n) z‖ ≤
      j.factorial * ex * D ^ j := by
    intro j hj
    have := norm_iteratedFDerivWithin_comp_le (g := Real.exp) (f := fun z => Ly y (Phi z))
      (n := j) (s := Uh n) (t := Set.univ) (N := ∞) Real.contDiff_exp.contDiffOn
      (contDiffOn_LyPhi y) (by exact_mod_cast le_top) uniqueDiffOn_univ
      isOpen_Uh.uniqueDiffOn (Set.mapsTo_univ _ _) hzU (C := ex) (D := D) ?_ ?_
    · exact this
    · intro i _
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_exp]
    · intro i hi1 hij
      have hcomp : iteratedFDerivWithin ℝ i (fun z => Ly y (Phi z)) (Uh n) z =
          (Ly y).compContinuousMultilinearMap (iteratedFDerivWithin ℝ i Phi (Uh n) z) :=
        (Ly y).iteratedFDerivWithin_comp_left (contDiffOn_Phi z hzU) isOpen_Uh.uniqueDiffOn hzU
          (by exact_mod_cast le_top)
      rw [hcomp]
      calc _ ≤ ‖Ly y‖ * ‖iteratedFDerivWithin ℝ i Phi (Uh n) z‖ :=
            ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ (1 + ‖y‖) ^ 2 * M' := by
            gcongr
            · exact norm_Ly_le y
            · exact (hM i (hij.trans hj) z hzK).trans (le_max_left _ _)
        _ = D := by rw [hD]; ring
        _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)
  -- Leibniz
  have hleib := norm_iteratedFDerivWithin_mul_le (N := ∞) contDiffOn_Kp (contDiffOn_expLyPhi y)
    isOpen_Uh.uniqueDiffOn hzU (n := k) (by exact_mod_cast le_top)
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (Kp n) (Uh n) z‖ *
        ‖iteratedFDerivWithin ℝ (k - i) (fun z => Real.exp (Ly y (Phi z))) (Uh n) z‖ ≤
      (k.choose i : ℝ) * (A * (k.factorial * ex * D ^ k)) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := hA i hik z hzK
    have h2 := hfdb (k - i) (Nat.sub_le _ _)
    have h3 : ((k - i).factorial : ℝ) ≤ k.factorial := by
      exact_mod_cast Nat.factorial_le (Nat.sub_le _ _)
    have h4 : D ^ (k - i) ≤ D ^ k := pow_le_pow_right₀ hD1 (Nat.sub_le _ _)
    have hex0 : 0 ≤ ex := (Real.exp_pos _).le
    have h5 : ‖iteratedFDerivWithin ℝ (k - i) (fun z => Real.exp (Ly y (Phi z))) (Uh n) z‖ ≤
        k.factorial * ex * D ^ k := h2.trans (by gcongr)
    calc _ ≤ (k.choose i : ℝ) * A * (k.factorial * ex * D ^ k) := by gcongr
      _ = _ := by ring
  have hsum := (hleib.trans (Finset.sum_le_sum hterm))
  rw [← Finset.sum_mul] at hsum
  have hchoose : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  rw [hchoose] at hsum
  -- bound on the exponential
  have hexb : ex ≤ Real.exp ((‖x0‖ + 1) / t0 * ‖y‖ - 1 / (6 * t0) * ‖y‖ ^ 2) := by
    rw [hex]
    apply Real.exp_le_exp.2
    obtain ⟨x, t⟩ := z
    simp only at hx ht1 ht2
    rw [Ly_apply]
    simp only [Phi]
    rw [real_inner_smul_right]
    have ht : 0 < t := by linarith
    have hin : inner ℝ y x ≤ ‖y‖ * (‖x0‖ + 1) :=
      (real_inner_le_norm y x).trans (by gcongr)
    have h1 : (2 * t)⁻¹ * inner ℝ y x ≤ (‖x0‖ + 1) / t0 * ‖y‖ := by
      have hinv : (2 * t)⁻¹ ≤ 1 / t0 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le ht0 (by linarith)
      have hP : 0 ≤ ‖y‖ * (‖x0‖ + 1) := by positivity
      calc (2 * t)⁻¹ * inner ℝ y x ≤ (2 * t)⁻¹ * (‖y‖ * (‖x0‖ + 1)) :=
            mul_le_mul_of_nonneg_left hin (by positivity)
        _ ≤ 1 / t0 * (‖y‖ * (‖x0‖ + 1)) := mul_le_mul_of_nonneg_right hinv hP
        _ = _ := by ring
    have h2 : 1 / (6 * t0) * ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 * (4 * t)⁻¹ := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      rw [mul_assoc, inv_mul_eq_div]
      have : (6 * t0) / (4 * t) ≥ 1 := by rw [ge_iff_le, le_div_iff₀ (by positivity)]; linarith
      nlinarith [sq_nonneg ‖y‖]
    linarith
  calc _ ≤ 2 ^ k * (A * (k.factorial * ex * D ^ k)) := hsum
    _ ≤ 2 ^ k * (A * (k.factorial * Real.exp ((‖x0‖ + 1) / t0 * ‖y‖ - 1 / (6 * t0) * ‖y‖ ^ 2) *
          D ^ k)) := by gcongr
    _ = _ := by
        rw [hD, gaussW, mul_pow, ← pow_mul, mul_comm 2 k]
        ring

end HeatLpAux

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace HeatLpAux
open HunterPDE.HeatFourier

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

lemma sub_mem_Uh {z : E × ℝ} (hz : z ∈ Uh n) (y : E) : z - (y, 0) ∈ Uh n :=
  ⟨Set.mem_univ _, by simpa using hz.2⟩

lemma heatKernel_eq_Kp (z : E × ℝ) (y : E) : heatKernel n (z.1 - y) z.2 = Kp n (z - (y, 0)) := by
  simp [Kp]

lemma contDiffOn_Kp_sub (y : E) : ContDiffOn ℝ ∞ (fun z : E × ℝ => Kp n (z - (y, 0))) (Uh n) :=
  contDiffOn_Kp.comp (contDiff_id.sub contDiff_const).contDiffOn fun z hz => sub_mem_Uh hz y

lemma continuousOn_iteratedFDeriv_Kp (k : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ k (Kp n)) (Uh n) := by
  have h := contDiffOn_Kp.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
    (isOpen_Uh (n := n)).uniqueDiffOn
  exact h.congr fun z hz => (iteratedFDerivWithin_of_isOpen k isOpen_Uh hz).symm

lemma iteratedFDeriv_g (f : E → ℝ) (k : ℕ) (y : E) {z : E × ℝ} (hz : z ∈ Uh n) :
    iteratedFDeriv ℝ k (fun z : E × ℝ => heatKernel n (z.1 - y) z.2 * f y) z =
      f y • iteratedFDeriv ℝ k (Kp n) (z - (y, 0)) := by
  have hfun : (fun z : E × ℝ => heatKernel n (z.1 - y) z.2 * f y) =
      f y • (fun z : E × ℝ => Kp n (z - (y, 0))) := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, heatKernel_eq_Kp]
    ring
  rw [hfun, iteratedFDeriv_const_smul_apply, iteratedFDeriv_comp_sub]
  exact ((contDiffOn_Kp_sub y).contDiffAt (isOpen_Uh.mem_nhds hz)).of_le
    (by exact_mod_cast le_top)

theorem heat_smooth_package {p : ℝ≥0∞} (hp : 1 ≤ p) (f : E → ℝ) (hf : MemLp f p volume) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ => heatSolution n f z.1 z.2) (Uh n) ∧
    (∀ (k : ℕ), ∀ z ∈ Uh n,
      Integrable (fun y => f y • iteratedFDeriv ℝ k (Kp n) (z - (y, 0)))) ∧
    (∀ (k : ℕ), ∀ z ∈ Uh n, iteratedFDeriv ℝ k (fun z : E × ℝ => heatSolution n f z.1 z.2) z =
      ∫ y, f y • iteratedFDeriv ℝ k (Kp n) (z - (y, 0))) := by
  set g : E × ℝ → E → ℝ := fun z y => heatKernel n (z.1 - y) z.2 * f y with hg
  have hu : (fun z : E × ℝ => heatSolution n f z.1 z.2) = fun z => ∫ y, g z y := rfl
  have hsmooth : ∀ y, ContDiffOn ℝ ∞ (fun z => g z y) (Uh n) := by
    intro y
    have : (fun z => g z y) = fun z => Kp n (z - (y, 0)) * f y := by
      funext z; simp only [hg, heatKernel_eq_Kp]
    rw [this]
    exact (contDiffOn_Kp_sub y).mul contDiffOn_const
  have hmeas : ∀ (k : ℕ), ∀ z ∈ Uh n,
      AEStronglyMeasurable (fun y => iteratedFDeriv ℝ k (fun z => g z y) z) volume := by
    intro k z hz
    have : (fun y => iteratedFDeriv ℝ k (fun z => g z y) z) =
        fun y => f y • iteratedFDeriv ℝ k (Kp n) (z - (y, 0)) :=
      funext fun y => iteratedFDeriv_g f k y hz
    rw [this]
    have hc : Continuous (fun y : E => iteratedFDeriv ℝ k (Kp n) (z - (y, 0))) :=
      (continuousOn_iteratedFDeriv_Kp k).comp_continuous (by fun_prop) fun y => sub_mem_Uh hz y
    exact hf.aestronglyMeasurable.smul hc.aestronglyMeasurable
  have hdom : ∀ (k : ℕ), ∀ z ∈ Uh n, ∃ ε > 0, ∃ b : E → ℝ, Integrable b ∧
      ∀ᵐ y, ∀ z' ∈ Metric.ball z ε, ‖iteratedFDeriv ℝ k (fun z => g z y) z'‖ ≤ b y := by
    intro k z hz
    obtain ⟨ε, hε, C, α, β, hα, hβ, hball, hbd⟩ := kernel_deriv_bound (n := n) k z hz
    refine ⟨ε, hε, fun y => C * (gaussW α β (2 * k) y * ‖f y‖),
      ((integrable_gaussW_mul hα hβ (2 * k) hp hf.norm).const_mul C), ?_⟩
    refine Filter.Eventually.of_forall fun y z' hz' => ?_
    rw [iteratedFDeriv_g f k y (hball hz'), norm_smul, ← iteratedFDeriv_comp_sub]
    have := hbd z' hz' y
    have h0 : 0 ≤ ‖f y‖ := norm_nonneg _
    calc ‖f y‖ * ‖iteratedFDeriv ℝ k (fun z => Kp n (z - (y, 0))) z'‖
        ≤ ‖f y‖ * (C * gaussW α β (2 * k) y) := mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring
  obtain ⟨h1, h2, h3⟩ := MeasureTheory.contDiffOn_integral_of_locally_dominated isOpen_Uh g hsmooth hmeas hdom
  refine ⟨hu ▸ h1, ?_, ?_⟩
  · intro k z hz
    have := h2 k z hz
    rwa [show (fun y => iteratedFDeriv ℝ k (fun z => g z y) z) =
        fun y => f y • iteratedFDeriv ℝ k (Kp n) (z - (y, 0)) from
      funext fun y => iteratedFDeriv_g f k y hz] at this
  · intro k z hz
    rw [hu, h3 k z hz]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => iteratedFDeriv_g f k y hz)

end HeatLpAux

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian

namespace HeatLpAux
open HunterPDE.HeatFourier

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

lemma deriv_slice_eq {h : E × ℝ → ℝ} {x : E} {t : ℝ} (hd : DifferentiableAt ℝ h (x, t)) :
    deriv (fun s => h (x, s)) t = iteratedFDeriv ℝ 1 h (x, t) (fun _ => ((0 : E), (1 : ℝ))) := by
  rw [iteratedFDeriv_one_apply]
  have hp : HasDerivAt (fun s : ℝ => ((x : E), s)) ((0 : E), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact (hd.hasFDerivAt.comp_hasDerivAt t hp).deriv

lemma iteratedFDeriv_slice {h : E × ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h (Uh n)) {x : E} {t : ℝ}
    (ht : 0 < t) (k : ℕ) :
    iteratedFDeriv ℝ k (fun y => h (y, t)) x =
      (iteratedFDeriv ℝ k h (x, t)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inl ℝ E ℝ := by
  set S : Set (E × ℝ) := Set.univ ×ˢ Set.Ioi (-t) with hS
  have hSo : IsOpen S := isOpen_univ.prod isOpen_Ioi
  set h' : E × ℝ → ℝ := fun w => h (w + ((0 : E), t)) with hh'
  have hh'S : ContDiffOn ℝ ∞ h' S := by
    refine hh.comp (contDiff_id.add contDiff_const).contDiffOn fun w hw => ?_
    refine ⟨Set.mem_univ _, ?_⟩
    have : -t < w.2 := hw.2
    show 0 < w.2 + t
    linarith
  have hpre : (ContinuousLinearMap.inl ℝ E ℝ) ⁻¹' S = Set.univ := by
    ext y; simp [hS, ht]
  have hfun : (fun y => h (y, t)) = h' ∘ (ContinuousLinearMap.inl ℝ E ℝ) := by
    funext y; simp [hh']
  have hx : (ContinuousLinearMap.inl ℝ E ℝ) x ∈ S := by simp [hS, ht]
  have := (ContinuousLinearMap.inl ℝ E ℝ).iteratedFDerivWithin_comp_right hh'S hSo.uniqueDiffOn
    (by rw [hpre]; exact uniqueDiffOn_univ) hx (i := k) (by exact_mod_cast le_top)
  rw [hpre, iteratedFDerivWithin_univ, iteratedFDerivWithin_of_isOpen k hSo hx] at this
  rw [hfun, this, hh', iteratedFDeriv_comp_add_right]
  simp

lemma laplacian_slice_eq {h : E × ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h (Uh n)) {x : E} {t : ℝ}
    (ht : 0 < t) :
    Δ (fun y => h (y, t)) x = ∑ i, iteratedFDeriv ℝ 2 h (x, t)
      ![((stdOrthonormalBasis ℝ E) i, (0 : ℝ)), ((stdOrthonormalBasis ℝ E) i, (0 : ℝ))] := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_slice hh ht 2, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  ext j : 1
  fin_cases j <;> simp


lemma heatKernel_eq_Kp' (x y : E) (t : ℝ) : heatKernel n (x - y) t = Kp n ((x, t) - (y, 0)) := by
  simp [Kp]

theorem heat_integrable {p : ℝ≥0∞} (hp : 1 ≤ p) (f : E → ℝ) (hf : MemLp f p volume) (x : E)
    (t : ℝ) (ht : 0 < t) : Integrable (fun y => heatKernel n (x - y) t * f y) := by
  have hz : ((x, t) : E × ℝ) ∈ Uh n := ⟨Set.mem_univ _, ht⟩
  have h := (heat_smooth_package hp f hf).2.1 0 (x, t) hz
  refine h.norm.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
  · have hc : Continuous (fun y : E => heatKernel n (x - y) t) := by
      have : (fun y : E => heatKernel n (x - y) t) = fun y => Kp n ((x, t) - (y, 0)) :=
        funext fun y => heatKernel_eq_Kp' x y t
      rw [this]
      exact (contDiffOn_Kp.continuousOn).comp_continuous (by fun_prop) (fun y => sub_mem_Uh hz y)
    exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · rw [norm_smul, norm_iteratedFDeriv_zero, heatKernel_eq_Kp' x y t, norm_mul, mul_comm]

theorem heat_eq {p : ℝ≥0∞} (hp : 1 ≤ p) (f : E → ℝ) (hf : MemLp f p volume) (x : E)
    (t : ℝ) (ht : 0 < t) :
    deriv (fun s : ℝ => heatSolution n f x s) t = Δ (fun y => heatSolution n f y t) x := by
  obtain ⟨hs, hint, hform⟩ := heat_smooth_package hp f hf
  have hz : ((x, t) : E × ℝ) ∈ Uh n := ⟨Set.mem_univ _, ht⟩
  set u := fun z : E × ℝ => heatSolution n f z.1 z.2 with hu
  have hd : DifferentiableAt ℝ u (x, t) :=
    (hs.contDiffAt (isOpen_Uh.mem_nhds hz)).differentiableAt (by simp)
  have e1 : deriv (fun s => heatSolution n f x s) t = deriv (fun s => u (x, s)) t := rfl
  have e2 : Δ (fun y => heatSolution n f y t) x = Δ (fun y => u (y, t)) x := rfl
  rw [e1, e2, deriv_slice_eq hd, laplacian_slice_eq hs ht, hform 1 _ hz, hform 2 _ hz,
    ContinuousMultilinearMap.integral_apply (hint 1 _ hz)]
  simp_rw [ContinuousMultilinearMap.integral_apply (hint 2 _ hz)]
  have hi : ∀ i, Integrable (fun y : E => (f y • iteratedFDeriv ℝ 2 (Kp n) ((x, t) - (y, 0)))
      ![((stdOrthonormalBasis ℝ E) i, (0 : ℝ)), ((stdOrthonormalBasis ℝ E) i, (0 : ℝ))]) := fun i =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E × ℝ) ℝ _).integrable_comp (hint 2 _ hz)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul, Prod.mk_sub_mk, sub_zero]
  rw [← Finset.mul_sum]
  congr 1
  have hK : deriv (fun s => Kp n (x - y, s)) t = Δ (fun y' => Kp n (y', t)) (x - y) :=
    (heatKernel_heat_equation n).2 (x - y) t ht
  have hzK : ((x - y, t) : E × ℝ) ∈ Uh n := ⟨Set.mem_univ _, ht⟩
  have hdK : DifferentiableAt ℝ (Kp n) (x - y, t) :=
    (contDiffOn_Kp.contDiffAt (isOpen_Uh.mem_nhds hzK)).differentiableAt (by simp)
  rw [deriv_slice_eq hdK, laplacian_slice_eq contDiffOn_Kp ht] at hK
  exact hK

end HeatLpAux

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace HeatLpAux
open HunterPDE.HeatFourier

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Hölder in the form `∫ |φ||h| ≤ ‖φ‖_q ‖h‖_p`. -/
lemma integral_norm_mul_le {p q : ℝ≥0∞} [hpq : p.HolderConjugate q] {φ h : E → ℝ}
    (hφ : MemLp φ q volume) (hh : MemLp h p volume) :
    ∫ y, ‖φ y‖ * ‖h y‖ ≤ (eLpNorm φ q volume).toReal * (eLpNorm h p volume).toReal := by
  have h1 : ∫ y, ‖φ y‖ * ‖h y‖ = (eLpNorm (fun y => φ y * h y) 1 volume).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm
      (f := fun y => φ y * h y) (hφ.aestronglyMeasurable.mul hh.aestronglyMeasurable)]
    simp [norm_mul]
  have h2 : eLpNorm (fun y => φ y * h y) 1 volume ≤ eLpNorm φ q volume * eLpNorm h p volume := by
    have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := q) (q := p) (r := 1)
      hφ.aestronglyMeasurable hh.aestronglyMeasurable (fun a b : ℝ => a * b) 1
      (Filter.Eventually.of_forall fun y => by simp [nnnorm_mul])
    simpa using this
  rw [h1, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hφ.eLpNorm_ne_top hh.eLpNorm_ne_top) h2

lemma memLp_comp_sub_left {G : E → ℝ} {q : ℝ≥0∞} (hG : MemLp G q volume) (x : E) :
    MemLp (fun y => G (x - y)) q volume :=
  hG.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)

lemma eLpNorm_comp_sub_left {G : E → ℝ} {q : ℝ≥0∞} (hG : AEStronglyMeasurable G volume) (x : E) :
    eLpNorm (fun y => G (x - y)) q volume = eLpNorm G q volume :=
  eLpNorm_comp_measurePreserving (g := G) hG (Measure.measurePreserving_sub_left volume x)

theorem tendsto_integral_conv_zero {G : E → ℝ} (hG0 : ∀ w, 0 ≤ G w)
    (hGdec : Tendsto G (cocompact E) (𝓝 0)) (hGq : ∀ q : ℝ≥0∞, MemLp G q volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {f : E → ℝ} (hf : MemLp f p volume) :
    Tendsto (fun x => ∫ y, G (x - y) * ‖f y‖) (cocompact E) (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  set q := p.conjExponent
  have hGm : AEStronglyMeasurable G volume := (hGq 1).aestronglyMeasurable
  set NG := (eLpNorm G q volume).toReal with hNG
  have hNG0 : 0 ≤ NG := ENNReal.toReal_nonneg
  -- Hölder bound for any `h ∈ Lᵖ`
  have hbound : ∀ (x : E) (h : E → ℝ), MemLp h p volume →
      Integrable (fun y => G (x - y) * ‖h y‖) ∧
      ∫ y, G (x - y) * ‖h y‖ ≤ NG * (eLpNorm h p volume).toReal := by
    intro x h hh
    have hGx := memLp_comp_sub_left (hGq q) x
    refine ⟨hGx.integrable_mul hh.norm, ?_⟩
    have := integral_norm_mul_le hGx hh
    rw [eLpNorm_comp_sub_left hGm x] at this
    refine le_trans (le_of_eq ?_) this
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp [Real.norm_eq_abs, abs_of_nonneg (hG0 _)]
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- approximate `f` by a compactly supported continuous `g`
  have hε1 : ENNReal.ofReal (ε / (4 * (NG + 1))) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  obtain ⟨g, hgc, hfg, hgcont, hgLp⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le hpt hε1
  have hgint : Integrable g volume := hgcont.integrable_of_hasCompactSupport hgc
  set I := ∫ y, ‖g y‖ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  set η := ε / (4 * (I + 1)) with hη
  have hη0 : 0 < η := by positivity
  -- decay of `G`
  have hGev : ∀ᶠ w in cocompact E, G w ≤ η :=
    hGdec.eventually (ge_mem_nhds (show (0 : ℝ) < η from hη0))
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 hGev
  obtain ⟨R', hR'⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  have hev : ∀ᶠ x in cocompact E, R + R' + 1 ≤ ‖x‖ :=
    tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hev] with x hx
  have hfgLp : MemLp (f - g) p volume := hf.sub hgLp
  obtain ⟨hi1, hb1⟩ := hbound x g hgLp
  obtain ⟨hi2, hb2⟩ := hbound x (f - g) hfgLp
  obtain ⟨hi3, -⟩ := hbound x f hf
  -- first term
  have hfirst : ∫ y, G (x - y) * ‖g y‖ ≤ η * I := by
    rw [hI, ← integral_const_mul]
    refine integral_mono hi1 (hgint.norm.const_mul η) fun y => ?_
    by_cases hy : y ∈ tsupport g
    · have hyR : ‖y‖ ≤ R := by simpa using hR hy
      have hxy : x - y ∈ Kᶜ := by
        intro hK'
        have := hR' hK'
        simp only [Metric.mem_closedBall, dist_zero_right] at this
        have := norm_sub_norm_le x y
        linarith
      exact mul_le_mul_of_nonneg_right (hKs hxy) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hy]; simp
  -- second term
  have hsecond : NG * (eLpNorm (f - g) p volume).toReal ≤ NG * (ε / (4 * (NG + 1))) := by
    gcongr
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hfg
  have hsplit : ∫ y, G (x - y) * ‖f y‖ ≤
      (∫ y, G (x - y) * ‖g y‖) + ∫ y, G (x - y) * ‖(f - g) y‖ := by
    refine le_trans ?_ (integral_add hi1 hi2).le
    refine integral_mono hi3 (hi1.add hi2) fun y => ?_
    simp only [Pi.sub_apply]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hG0 _)
    have := norm_sub_norm_le (f y) (g y)
    linarith [norm_nonneg (f y - g y)]
  have hF0 : 0 ≤ ∫ y, G (x - y) * ‖f y‖ :=
    integral_nonneg fun y => mul_nonneg (hG0 _) (norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hF0]
  have h3 : η * I ≤ ε / 4 := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h4 : NG * (ε / (4 * (NG + 1))) ≤ ε / 4 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

theorem heat_decay {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) (f : E → ℝ) (hf : MemLp f p volume)
    (k : ℕ) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun x : E =>
      ‖iteratedFDeriv ℝ k (fun z : E × ℝ => heatSolution n f z.1 z.2) (x, t)‖)
      (cocompact _) (𝓝 0) := by
  obtain ⟨-, -, hform⟩ := heat_smooth_package hp f hf
  have hz0 : (((0 : E), t) : E × ℝ) ∈ Uh n := ⟨Set.mem_univ _, ht⟩
  obtain ⟨ε, hε, C, α, β, hα, hβ, -, hbd⟩ := kernel_deriv_bound (n := n) k ((0 : E), t) hz0
  have hKb : ∀ w : E, ‖iteratedFDeriv ℝ k (Kp n) (w, t)‖ ≤ C * gaussW α β (2 * k) w := by
    intro w
    have := hbd ((0 : E), t) (Metric.mem_ball_self hε) (-w)
    rw [iteratedFDeriv_comp_sub] at this
    have e : (((0 : E), t) : E × ℝ) - (-w, 0) = (w, t) := by simp
    rw [e] at this
    simpa [gaussW, norm_neg] using this
  have hT := (tendsto_integral_conv_zero (G := gaussW α β (2 * k)) (gaussW_nonneg _ _ _)
    (tendsto_gaussW hα hβ _) (memLp_gaussW hα hβ _) hp hpt hf).const_mul C
  rw [mul_zero] at hT
  refine squeeze_zero (fun x => norm_nonneg _) (fun x => ?_) hT
  have hzx : ((x, t) : E × ℝ) ∈ Uh n := ⟨Set.mem_univ _, ht⟩
  rw [hform k _ hzx, ← integral_const_mul]
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hint : Integrable (fun y => C * (gaussW α β (2 * k) (x - y) * ‖f y‖)) :=
    ((memLp_comp_sub_left (memLp_gaussW hα hβ (2 * k) (p.conjExponent)) x).integrable_mul
      hf.norm).const_mul C
  refine norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_smul]
  have e : ((x, t) : E × ℝ) - (y, 0) = (x - y, t) := by simp
  rw [e]
  calc ‖f y‖ * ‖iteratedFDeriv ℝ k (Kp n) (x - y, t)‖
      ≤ ‖f y‖ * (C * gaussW α β (2 * k) (x - y)) :=
        mul_le_mul_of_nonneg_left (hKb _) (norm_nonneg _)
    _ = _ := by ring

end HeatLpAux

open HunterPDE.HeatFourier
open MeasureTheory Filter Topology
open scoped ContDiff Laplacian ENNReal

theorem solution (n : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : MemLp f p volume) :
    (∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 < t →
      Integrable (fun y => heatKernel n (x - y) t * f y)) ∧
    ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) × ℝ => heatSolution n f z.1 z.2)
      (Set.univ ×ˢ Set.Ioi 0) ∧
    (∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 < t →
      deriv (fun s : ℝ => heatSolution n f x s) t = Δ (fun y => heatSolution n f y t) x) ∧
    (p ≠ ⊤ →
      (∀ (k : ℕ) (t : ℝ), 0 < t →
        Tendsto (fun x : EuclideanSpace ℝ (Fin n) =>
          ‖iteratedFDeriv ℝ k (fun z : EuclideanSpace ℝ (Fin n) × ℝ => heatSolution n f z.1 z.2)
            (x, t)‖) (cocompact _) (𝓝 0)) ∧
      Tendsto (fun t : ℝ => eLpNorm (fun x => heatSolution n f x t - f x) p volume)
        (𝓝[>] 0) (𝓝 0)) :=
  ⟨fun x t ht => HeatLpAux.heat_integrable hp f hf x t ht,
   (HeatLpAux.heat_smooth_package hp f hf).1,
   fun x t ht => HeatLpAux.heat_eq hp f hf x t ht,
   fun hpt => ⟨fun k t ht => HeatLpAux.heat_decay hp hpt f hf k t ht,
     HunterPDE.HeatFourier.heatSolution_tendsto_Lp n p hp hpt f hf⟩⟩
