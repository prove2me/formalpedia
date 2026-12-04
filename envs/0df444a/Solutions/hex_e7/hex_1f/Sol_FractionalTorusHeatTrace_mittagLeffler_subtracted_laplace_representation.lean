-- Prove2me | solution 1 for FractionalTorusHeatTrace.mittagLeffler_subtracted_laplace_representation
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-03T17:45:57.135448+00:00
-- url     : https://prove2.me/submissions/a31074e8-a59d-43c6-b369-d3ea8410a2d2

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence
import Theorems.hex_29.hex_dd.Thm_FractionalTorusHeatTrace_mainardiWright_eq_subordinator_pushforward_and_bound
import Theorems.hex_92.hex_cc.Thm_FractionalTorusHeatTrace_stableSubordinator_fourier_density_and_ray_rotation
import Theorems.hex_1a.hex_a8.Thm_FractionalTorusHeatTrace_exists_unique_stableSubordinatorMeasure

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace FractionalTorusHeatTrace

/-- Indexing shift `∑ j ∈ Finset.Icc 1 K, g j = ∑ n ∈ Finset.range K, g (n + 1)`. -/
private lemma sum_Icc_one_eq_sum_range_succ_9B {α : Type*} [AddCommMonoid α]
    (g : ℕ → α) (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, g j = ∑ n ∈ Finset.range K, g (n + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hset : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : K + 1 ∉ Finset.Icc 1 K := by simp only [Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert hnot, add_comm]

/-- Exponential Taylor series `HasSum` over `ℝ`. -/
private lemma hasSum_pow_div_factorial_exp_9B (x : ℝ) :
    HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x

/-- Gamma `lintegral` via `integrable_of_integral_ne_zero` (no manual tail split). -/
private lemma lintegral_gamma_integrand_9B (s : ℝ) (hs : 0 < s) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x) * x ^ (s - 1)) =
      ENNReal.ofReal (Real.Gamma s) := by
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 0) volume :=
    Integrable.of_integral_ne_zero (by
      rw [← Real.Gamma_eq_integral hs]
      exact (Real.Gamma_pos_of_pos hs).ne')
  rw [Real.Gamma_eq_integral hs]
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
      have hx0 : 0 < x := hx
      exact mul_nonneg (Real.exp_pos (-x)).le (Real.rpow_nonneg hx0.le (s - 1)))).symm

/-- Scaled Gamma `lintegral`: `∫⁻ λ in (0, ∞), ofReal (exp (-λ u) * λ^(q - 1)) = ofReal (Γ(q) u^(-q))`. -/
private lemma lintegral_exp_neg_mul_rpow_scaled_9B (q u : ℝ) (hq : 0 < q) (hu : 0 < u) :
    ∫⁻ lam in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * u) * lam ^ (q - 1)) =
      ENNReal.ofReal (Real.Gamma q * u ^ (-q)) := by
  have himg : (fun lam : ℝ => lam * u) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨lam, hlam, rfl⟩; have hlam0 : 0 < lam := hlam; exact mul_pos hlam0 hu
    · intro hy; have hy0 : 0 < y := hy; exact ⟨y / u, div_pos hy0 hu, div_mul_cancel₀ y hu.ne'⟩
  have hf' : ∀ lam ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => x * u) u (Set.Ioi 0) lam :=
    fun lam _ => ((hasDerivAt_id lam).mul_const u).hasDerivWithinAt.congr_deriv (by ring)
  have hinj : Set.InjOn (fun lam : ℝ => lam * u) (Set.Ioi (0 : ℝ)) :=
    fun _ _ _ _ hab => mul_right_cancel₀ hu.ne' hab
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hinj
    (fun x : ℝ => ENNReal.ofReal (Real.exp (-x) * x ^ (q - 1)))
  have hstep :
      ∫⁻ lam in Set.Ioi (0 : ℝ),
        ENNReal.ofReal |u| * ENNReal.ofReal (Real.exp (-(lam * u)) * (lam * u) ^ (q - 1)) =
      ENNReal.ofReal (u ^ q) *
        ∫⁻ lam in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * u) * lam ^ (q - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun lam hlam => ?_)
    have hlam0 : 0 < lam := hlam
    dsimp only
    rw [abs_of_pos hu, ← ENNReal.ofReal_mul hu.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le q),
      Real.mul_rpow hlam0.le hu.le, neg_mul]
    congr 1
    have huq : u * u ^ (q - 1) = u ^ q := by
      conv_lhs => lhs; rw [← Real.rpow_one u]
      rw [← Real.rpow_add hu, show (1 : ℝ) + (q - 1) = q by ring]
    calc
      u * (Real.exp (-(lam * u)) * (lam ^ (q - 1) * u ^ (q - 1)))
          = (u * u ^ (q - 1)) * (Real.exp (-(lam * u)) * lam ^ (q - 1)) := by ring
      _ = u ^ q * (Real.exp (-(lam * u)) * lam ^ (q - 1)) := by rw [huq]
  have hγ := lintegral_gamma_integrand_9B q hq
  rw [← himg, hjac, hstep] at hγ
  have hmul := congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (u ^ (-q)) * z) hγ
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le (-q)),
    ← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le (-q)), mul_comm (u ^ (-q))] at hmul
  exact hmul

/-- Power-substituted Gamma `lintegral`:
`∫⁻ λ in (0, ∞), ofReal (exp (-λ^β) * λ^(q - 1)) = ofReal (Γ(q / β) / β)`. -/
private lemma lintegral_exp_neg_rpow_mul_rpow_9B (β q : ℝ) (hβ : 0 < β) (hq : 0 < q) :
    ∫⁻ lam in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-lam ^ β) * lam ^ (q - 1)) =
      ENNReal.ofReal (Real.Gamma (q / β) / β) := by
  let e : ℝ := 1 / β
  have he : 0 < e := div_pos one_pos hβ
  have hβne : β ≠ 0 := hβ.ne'
  have heβ : e * β = 1 := by dsimp [e]; field_simp
  have himg : (fun w : ℝ => w ^ e) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨w, hw, rfl⟩; have hw0 : 0 < w := hw; exact Real.rpow_pos_of_pos hw0 e
    · intro hy; have hy0 : 0 < y := hy
      refine ⟨y ^ β, Real.rpow_pos_of_pos hy0 β, ?_⟩
      rw [← Real.rpow_mul hy0.le, mul_comm, heβ, Real.rpow_one]
  have hf' : ∀ w ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => x ^ e) (e * w ^ (e - 1)) (Set.Ioi 0) w := by
    intro w hw; have hw0 : 0 < w := hw
    exact (Real.hasDerivAt_rpow_const (p := e) (Or.inl hw0.ne')).hasDerivWithinAt
  have hinj : Set.InjOn (fun w : ℝ => w ^ e) (Set.Ioi (0 : ℝ)) := by
    intro a ha b hb hab
    have ha0 : 0 < a := ha; have hb0 : 0 < b := hb
    have h1 := congrArg (fun x : ℝ => x ^ β) hab
    dsimp only at h1
    rw [← Real.rpow_mul ha0.le, ← Real.rpow_mul hb0.le, heβ, Real.rpow_one, Real.rpow_one] at h1
    exact h1
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hinj
    (fun lam : ℝ => ENNReal.ofReal (Real.exp (-lam ^ β) * lam ^ (q - 1)))
  rw [himg] at hjac
  rw [hjac]
  have hrew :
      ∫⁻ w in Set.Ioi (0 : ℝ),
        ENNReal.ofReal |e * w ^ (e - 1)| *
          ENNReal.ofReal (Real.exp (-(w ^ e) ^ β) * (w ^ e) ^ (q - 1)) =
      ENNReal.ofReal e *
        ∫⁻ w in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-w) * w ^ (q / β - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => ?_)
    have hw0 : 0 < w := hw
    have hpos : 0 < e * w ^ (e - 1) := mul_pos he (Real.rpow_pos_of_pos hw0 (e - 1))
    dsimp only
    rw [abs_of_pos hpos, ← ENNReal.ofReal_mul hpos.le, ← ENNReal.ofReal_mul he.le]
    congr 1
    rw [← Real.rpow_mul hw0.le, ← Real.rpow_mul hw0.le, heβ, Real.rpow_one]
    have hexp : w ^ (e - 1) * w ^ (e * (q - 1)) = w ^ (q / β - 1) := by
      rw [← Real.rpow_add hw0]; congr 1; dsimp [e]; field_simp; ring
    calc
      e * w ^ (e - 1) * (Real.exp (-w) * w ^ (e * (q - 1)))
          = e * (Real.exp (-w) * (w ^ (e - 1) * w ^ (e * (q - 1)))) := by ring
      _ = e * (Real.exp (-w) * w ^ (q / β - 1)) := by rw [hexp]
  rw [hrew, lintegral_gamma_integrand_9B (q / β) (div_pos hq hβ), ← ENNReal.ofReal_mul he.le]
  congr 1; dsimp [e]; ring

/-- Exact monomial Laplace integral on `(0, ∞)`:
`∫ r in (0, ∞), r^n * exp (-y * r) = n! * y^(-(n + 1))`. -/
private lemma integral_pow_mul_exp_neg_mul_9B (n : ℕ) (y : ℝ) (hy : 0 < y) :
    IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-y * r)) (Set.Ioi 0) volume ∧
    ∫ r in Set.Ioi (0 : ℝ), r ^ n * Real.exp (-y * r) =
      (n.factorial : ℝ) * y ^ (-((n : ℝ) + 1)) := by
  have hlint :
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ n * Real.exp (-y * r)) =
      ENNReal.ofReal ((n.factorial : ℝ) * y ^ (-((n : ℝ) + 1))) := by
    have h := lintegral_exp_neg_mul_rpow_scaled_9B ((n : ℝ) + 1) y (by positivity) hy
    rw [Real.Gamma_nat_eq_factorial n] at h
    rw [← h]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 < r := hr
    rw [show ((n : ℝ) + 1) - 1 = (n : ℝ) by ring, Real.rpow_natCast, mul_comm (r ^ n),
      show -y * r = -r * y by ring]
  have hnonneg : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ r ^ n * Real.exp (-y * r) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
      have hr0 : 0 < r := hr
      exact mul_nonneg (pow_nonneg hr0.le n) (Real.exp_pos (-y * r)).le
  have hint : IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-y * r)) (Set.Ioi 0) volume := by
    refine ⟨((continuous_pow n).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnonneg, hlint]
    exact ENNReal.ofReal_lt_top
  have hval : ∫ r in Set.Ioi (0 : ℝ), r ^ n * Real.exp (-y * r) =
      (n.factorial : ℝ) * y ^ (-((n : ℝ) + 1)) := by
    have h := ofReal_integral_eq_lintegral_ofReal hint hnonneg
    rw [hlint] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnonneg)
      (mul_nonneg (Nat.cast_nonneg n.factorial) (Real.rpow_nonneg hy.le (-((n : ℝ) + 1))))).mp h
  exact ⟨hint, hval⟩

/-- Uniform Gamma lower bound `exp (-2) ≤ Γ(r)` for all `r ≥ 1`. -/
private lemma exp_neg_two_le_gamma_9B (r : ℝ) (hr : 1 ≤ r) :
    Real.exp (-2) ≤ Real.Gamma r := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (r - 1)) (Set.Ioi 0) volume :=
    Integrable.of_integral_ne_zero (by
      rw [← Real.Gamma_eq_integral hr0]
      exact (Real.Gamma_pos_of_pos hr0).ne')
  have hsub : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun x hx => lt_trans zero_lt_one hx.1
  have h1 : ∫ x in Set.Ioc (1 : ℝ) 2, Real.exp (-x) * x ^ (r - 1) ≤ Real.Gamma r := by
    rw [Real.Gamma_eq_integral hr0]
    exact setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
        have hx0 : 0 < x := hx
        exact mul_nonneg (Real.exp_pos (-x)).le (Real.rpow_nonneg hx0.le (r - 1)))
      (ae_of_all volume hsub)
  have hconst : IntegrableOn (fun _ : ℝ => Real.exp (-2)) (Set.Ioc (1 : ℝ) 2) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have h2 := integral_mono_ae hconst (hint.mono_set hsub)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
      have hexp : Real.exp (-2) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith [hx.2])
      have hpow : (1 : ℝ) ≤ x ^ (r - 1) := Real.one_le_rpow hx.1.le (by linarith)
      nlinarith [Real.exp_pos (-x)])
  have hvol : (volume (Set.Ioc (1 : ℝ) 2)).toReal = 1 := by
    rw [Real.volume_Ioc, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, ENNReal.toReal_one]
  rw [setIntegral_const, smul_eq_mul, Measure.real, hvol, one_mul] at h2
  exact le_trans h2 h1

/-- Factorial lower bound `m! * Γ(r) ≤ Γ(r + m)` for `r ≥ 1` and `m : ℕ`. -/
private lemma factorial_mul_gamma_le_gamma_add_9B (r : ℝ) (hr : 1 ≤ r) :
    ∀ m : ℕ, (m.factorial : ℝ) * Real.Gamma r ≤ Real.Gamma (r + (m : ℝ))
  | 0 => by simp
  | m + 1 => by
    have ih := factorial_mul_gamma_le_gamma_add_9B r hr m
    have hrm_pos : 0 < r + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hΓ : Real.Gamma (r + ((m + 1 : ℕ) : ℝ)) = (r + (m : ℝ)) * Real.Gamma (r + (m : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hrm_pos.ne']
    rw [hΓ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc]
    exact mul_le_mul (by linarith) ih
      (mul_nonneg (Nat.cast_nonneg m.factorial) (Real.Gamma_pos_of_pos (by linarith)).le)
      hrm_pos.le

/-- Entire convergence of the Mittag–Leffler series `∑ k, y^k / Γ(β k + 1)` via residue classes. -/
private lemma summable_pow_div_gamma_9B (β y : ℝ) (hβ : 0 < β) (hy : 0 < y) :
    Summable (fun k : ℕ => y ^ k / Real.Gamma (β * (k : ℝ) + 1)) := by
  obtain ⟨M, hM_ge⟩ := exists_nat_ge (max (1 : ℝ) β⁻¹)
  have hM_pos : 0 < M := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) := le_trans (le_max_left 1 β⁻¹) hM_ge
    exact_mod_cast (lt_of_lt_of_le zero_lt_one h1)
  have hMβ : 1 ≤ β * (M : ℝ) := by
    have h1 : β⁻¹ ≤ (M : ℝ) := le_trans (le_max_right 1 β⁻¹) hM_ge
    have h2 := mul_le_mul_of_nonneg_left h1 hβ.le
    rwa [mul_inv_cancel₀ hβ.ne'] at h2
  let f : ℕ → ℝ := fun k => y ^ k / Real.Gamma (β * (k : ℝ) + 1)
  let fj : Fin M → ℕ → ℝ := fun j k =>
    if (⟨k % M, Nat.mod_lt k hM_pos⟩ : Fin M) = j then f k else 0
  have hdecomp : f = fun k => ∑ j : Fin M, fj j k := by
    funext k; dsimp only [fj]
    rw [Finset.sum_ite_eq Finset.univ (⟨k % M, Nat.mod_lt k hM_pos⟩ : Fin M) (fun _ => f k)]
    simp
  change Summable f
  rw [hdecomp]
  refine summable_sum fun j _ => ?_
  have hinj : Function.Injective (fun m : ℕ => M * m + j.1) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hM_pos (Nat.add_right_cancel h)
  have hvanish : ∀ k : ℕ, k ∉ Set.range (fun m : ℕ => M * m + j.1) → fj j k = 0 := by
    intro k hk; dsimp only [fj]; rw [if_neg]; intro hmod; apply hk
    have hval : k % M = j.1 := congrArg Fin.val hmod
    have hdiv := Nat.div_add_mod k M
    rw [hval] at hdiv
    exact ⟨k / M, hdiv⟩
  refine (hinj.summable_iff hvanish).mp ?_
  have hcomp : (fj j ∘ fun m : ℕ => M * m + j.1) = fun m : ℕ => f (M * m + j.1) := by
    funext m
    change (if (⟨(M * m + j.1) % M, Nat.mod_lt (M * m + j.1) hM_pos⟩ : Fin M) = j
      then f (M * m + j.1) else 0) = f (M * m + j.1)
    have hfin : (⟨(M * m + j.1) % M, Nat.mod_lt (M * m + j.1) hM_pos⟩ : Fin M) = j :=
      Fin.ext (by dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2])
    rw [if_pos hfin]
  rw [hcomp]
  have hdom : Summable (fun m : ℕ => (Real.exp 2 * y ^ j.1) * ((y ^ M) ^ m / (m.factorial : ℝ))) :=
    (hasSum_pow_div_factorial_exp_9B (y ^ M)).summable.mul_left (Real.exp 2 * y ^ j.1)
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hdom
  · dsimp only [f]
    exact div_nonneg (pow_nonneg hy.le (M * m + j.1))
      (Real.Gamma_pos_of_pos (by positivity : 0 < β * ((M * m + j.1 : ℕ) : ℝ) + 1)).le
  · dsimp only [f]
    let r : ℝ := β * ((M * m + j.1 : ℕ) : ℝ) + 1 - (m : ℝ)
    have hr1 : 1 ≤ r := by
      dsimp only [r]; push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j.1]
    have hΓ_lb : Real.exp (-2) * (m.factorial : ℝ) ≤
        Real.Gamma (β * ((M * m + j.1 : ℕ) : ℝ) + 1) := by
      have h1 := factorial_mul_gamma_le_gamma_add_9B r hr1 m
      have h2 := exp_neg_two_le_gamma_9B r hr1
      have hadd : r + (m : ℝ) = β * ((M * m + j.1 : ℕ) : ℝ) + 1 := by dsimp only [r]; ring
      rw [hadd] at h1
      have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m.factorial)
      linarith
    have hden_pos : 0 < Real.exp (-2) * (m.factorial : ℝ) :=
      mul_pos (Real.exp_pos (-2)) (Nat.cast_pos.mpr (Nat.factorial_pos m))
    refine le_trans (div_le_div_of_nonneg_left (pow_nonneg hy.le (M * m + j.1)) hden_pos hΓ_lb) ?_
    rw [pow_add, pow_mul, Real.exp_neg 2]
    have hexp2 : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
    exact le_rfl

/-- Negative-moment `lintegral` of a `β`-stable subordinator (`α = 2 * β`):
`∫⁻ u in (0, ∞), ofReal (u^(-q)) ∂μ = ofReal (Γ(q / β) / (β * Γ(q)))` for `q > 0`. -/
private lemma lintegral_neg_moment_subordinator_9B
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (μ : Measure ℝ) (hμ : IsStableSubordinatorMeasure (2 * β) μ)
    (q : ℝ) (hq : 0 < q) :
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-q)) ∂μ =
      ENNReal.ofReal (Real.Gamma (q / β) / (β * Real.Gamma q)) := by
  have : IsProbabilityMeasure μ := hμ.isProb
  have hΓq : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq
  have hae_pos : ∀ᵐ u ∂μ, u ∈ Set.Ioi (0 : ℝ) := by
    rw [ae_iff]; simpa [Set.Ioi, Set.Iic, not_lt] using hμ.supported_pos
  have hμ_restrict : μ.restrict (Set.Ioi 0) = μ := Measure.restrict_eq_self_of_ae_mem hae_pos
  have h2β_half : 2 * β / 2 = β := by ring
  have hlap_lint : ∀ lam : ℝ, 0 ≤ lam →
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * u)) ∂μ =
        ENNReal.ofReal (Real.exp (-lam ^ β)) := by
    intro lam hlam
    have hint_exp : Integrable (fun u : ℝ => Real.exp (-lam * u)) μ := by
      refine Integrable.of_bound
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable 1 ?_
      filter_upwards [hae_pos] with u hu
      have hu0 : 0 < u := hu
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-lam * u))]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    rw [hμ_restrict, ← ofReal_integral_eq_lintegral_ofReal hint_exp
      (ae_of_all μ fun u => (Real.exp_pos (-lam * u)).le), hμ.laplace lam hlam, h2β_half]
  have hprod_meas : Measurable (Function.uncurry fun u lam : ℝ =>
      ENNReal.ofReal (Real.exp (-lam * u) * lam ^ (q - 1))) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp (measurable_snd.neg.mul measurable_fst)).mul
        (measurable_snd.pow_const (q - 1)))
  have htonelli :
      ENNReal.ofReal (Real.Gamma q) * ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-q)) ∂μ =
        ENNReal.ofReal (Real.Gamma (q / β) / β) := by
    calc
      ENNReal.ofReal (Real.Gamma q) * ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-q)) ∂μ
          = ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.Gamma q * u ^ (-q)) ∂μ := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ =>
              (ENNReal.ofReal_mul hΓq.le).symm)
      _ = ∫⁻ u in Set.Ioi (0 : ℝ),
            (∫⁻ lam in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * u) * lam ^ (q - 1))) ∂μ := by
            refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
            have hu0 : 0 < u := hu
            exact (lintegral_exp_neg_mul_rpow_scaled_9B q u hq hu0).symm
      _ = ∫⁻ lam in Set.Ioi (0 : ℝ),
            (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * u) * lam ^ (q - 1)) ∂μ) :=
            lintegral_lintegral_swap hprod_meas.aemeasurable
      _ = ∫⁻ lam in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-lam ^ β) * lam ^ (q - 1)) := by
            refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun lam hlam => ?_)
            have hlam0 : 0 < lam := hlam
            have hfac : ∀ u : ℝ,
                ENNReal.ofReal (Real.exp (-lam * u) * lam ^ (q - 1)) =
                  ENNReal.ofReal (lam ^ (q - 1)) * ENNReal.ofReal (Real.exp (-lam * u)) := fun u => by
              rw [mul_comm, ENNReal.ofReal_mul (Real.rpow_nonneg hlam0.le (q - 1))]
            simp_rw [hfac]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlap_lint lam hlam0.le,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam0.le (q - 1)), mul_comm]
      _ = ENNReal.ofReal (Real.Gamma (q / β) / β) :=
            lintegral_exp_neg_rpow_mul_rpow_9B β q hβ0 hq
  have hmul := congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (Real.Gamma q)⁻¹ * z) htonelli
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hΓq.le),
    inv_mul_cancel₀ hΓq.ne', ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hΓq.le)] at hmul
  refine hmul.trans (congrArg ENNReal.ofReal ?_)
  have hβne : β ≠ 0 := hβ0.ne'
  have hΓne : Real.Gamma q ≠ 0 := hΓq.ne'
  field_simp

theorem mittagLeffler_subtracted_laplace_representation_proof
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (K : ℕ) (y : ℝ) (hy : 0 < y) :
    IntegrableOn (fun r : ℝ => mainardiWrightRemainder β K r * Real.exp (-y * r))
      (Set.Ioi 0) volume ∧
    FractionalCalc.mittagLeffler β 1 (-y) -
      ∑ j ∈ Finset.Icc 1 K,
        ((-1 : ℝ) ^ (j - 1) / Real.Gamma (1 - β * (j : ℝ))) * y ^ (-(j : ℝ)) =
      ∫ r in Set.Ioi (0 : ℝ), mainardiWrightRemainder β K r * Real.exp (-y * r) ∂volume := by
  let p : ℝ → ℝ := fun u =>
    (1 / Real.pi) *
      (∫ η in Set.Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
          ((η ^ β : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Real.pi * β / 2 : ℝ) : ℂ)))).re
  obtain ⟨hMW_cont, hMW_push, hMW_nonneg, _⟩ :=
    mainardiWright_eq_subordinator_pushforward_and_bound β hβ0 hβ1
  have h2β0 : 0 < 2 * β := by linarith
  have h2β2 : 2 * β < 2 := by linarith
  obtain ⟨μ, hμ, _⟩ := exists_unique_stableSubordinatorMeasure (2 * β) h2β0 h2β2
  have : IsProbabilityMeasure μ := hμ.isProb
  obtain ⟨hp7C_cont, _, hμ_dens7C, _⟩ :=
    stableSubordinator_fourier_density_and_ray_rotation (2 * β) h2β0 h2β2 μ hμ
  have h2β_half : 2 * β / 2 = β := by ring
  have h2β_pi4 : Real.pi * (2 * β) / 4 = Real.pi * β / 2 := by ring
  have hp_cont : Continuous p := by simpa only [p, h2β_half, h2β_pi4] using hp7C_cont
  have hμ_dens : μ = volume.withDensity (fun u => ENNReal.ofReal (p u)) := by
    simpa only [p, h2β_half, h2β_pi4] using hμ_dens7C
  -- 1. Exact `k`-th moment of `mainardiWright β` in `ℝ≥0∞`
  have hMW_moment_lint : ∀ k : ℕ,
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ k * mainardiWright β r) =
        ENNReal.ofReal ((k.factorial : ℝ) / Real.Gamma (β * (k : ℝ) + 1)) := by
    intro k
    let e : ℝ := -(1 / β)
    have hβne : β ≠ 0 := hβ0.ne'
    have heβ : e * (-β) = 1 := by dsimp [e]; field_simp
    have himg : (fun r : ℝ => r ^ e) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
      ext u; simp only [Set.mem_image, Set.mem_Ioi]
      constructor
      · rintro ⟨r, hr, rfl⟩; have hr0 : 0 < r := hr; exact Real.rpow_pos_of_pos hr0 e
      · intro hu; have hu0 : 0 < u := hu
        refine ⟨u ^ (-β), Real.rpow_pos_of_pos hu0 (-β), ?_⟩
        rw [← Real.rpow_mul hu0.le, mul_comm, heβ, Real.rpow_one]
    have hf' : ∀ r ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun x : ℝ => x ^ e) (e * r ^ (e - 1)) (Set.Ioi 0) r := by
      intro r hr; have hr0 : 0 < r := hr
      exact (Real.hasDerivAt_rpow_const (p := e) (Or.inl hr0.ne')).hasDerivWithinAt
    have hinj : Set.InjOn (fun r : ℝ => r ^ e) (Set.Ioi (0 : ℝ)) := by
      intro r₁ hr₁ r₂ hr₂ h
      have hr₁0 : 0 < r₁ := hr₁; have hr₂0 : 0 < r₂ := hr₂
      have h1 := congrArg (fun x : ℝ => x ^ (-β)) h
      dsimp only at h1
      rw [← Real.rpow_mul hr₁0.le, ← Real.rpow_mul hr₂0.le, heβ, Real.rpow_one, Real.rpow_one] at h1
      exact h1
    have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hinj
      (fun u : ℝ => ENNReal.ofReal (u ^ (-((k : ℝ) * β)) * p u))
    rw [himg] at hjac
    have hpush_lint :
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ k * mainardiWright β r) =
        ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-((k : ℝ) * β)) * p u) := by
      rw [hjac]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr0 : 0 < r := hr
      have habs_deriv : |e * r ^ (e - 1)| = β⁻¹ * r ^ (-(1 / β) - 1) := by
        rw [abs_mul, show |e| = β⁻¹ by dsimp [e]; rw [abs_neg, one_div, abs_of_pos (inv_pos.mpr hβ0)],
          abs_of_pos (Real.rpow_pos_of_pos hr0 (e - 1))]
      have hrpow_k : (r ^ e) ^ (-((k : ℝ) * β)) = r ^ k := by
        rw [← Real.rpow_mul hr0.le,
          show e * (-((k : ℝ) * β)) = (k : ℝ) by dsimp [e]; field_simp, Real.rpow_natCast]
      rw [habs_deriv, hrpow_k, ← ENNReal.ofReal_mul
        (mul_nonneg (inv_nonneg.mpr hβ0.le) (Real.rpow_nonneg hr0.le (-(1 / β) - 1)))]
      congr 1; rw [hMW_push r hr0]; dsimp only [e]; ring
    have hmu_lint :
        ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-((k : ℝ) * β)) * p u) =
        ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-((k : ℝ) * β))) ∂μ := by
      symm
      have hp_aem : AEMeasurable (fun u : ℝ => ENNReal.ofReal (p u)) volume :=
        (ENNReal.measurable_ofReal.comp hp_cont.measurable).aemeasurable
      have hind_aem : AEMeasurable
          ((Set.Ioi (0 : ℝ)).indicator (fun x : ℝ => ENNReal.ofReal (x ^ (-((k : ℝ) * β))))) volume :=
        ((show Measurable (fun x : ℝ => ENNReal.ofReal (x ^ (-((k : ℝ) * β)))) from
          ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-((k : ℝ) * β)))).indicator
          measurableSet_Ioi).aemeasurable
      rw [← lintegral_indicator measurableSet_Ioi, hμ_dens,
        lintegral_withDensity_eq_lintegral_mul₀ hp_aem hind_aem,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun u => ?_
      dsimp only [Pi.mul_apply]
      by_cases hu : u ∈ Set.Ioi (0 : ℝ)
      · have hu0 : 0 < u := hu
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, mul_comm,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hu0.le (-((k : ℝ) * β)))]
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero]
    rw [hpush_lint, hmu_lint]
    cases k with
    | zero =>
      have hae_pos : ∀ᵐ u ∂μ, u ∈ Set.Ioi (0 : ℝ) := by
        rw [ae_iff]; simpa [Set.Ioi, Set.Iic, not_lt] using hμ.supported_pos
      simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, ENNReal.ofReal_one,
        lintegral_const, Measure.restrict_eq_self_of_ae_mem hae_pos, measure_univ, one_mul,
        Nat.factorial_zero, Nat.cast_one, mul_zero, zero_add, Real.Gamma_one, div_one]
    | succ m =>
      set k : ℕ := m + 1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hq_pos : 0 < (k : ℝ) * β := mul_pos hk_pos hβ0
      rw [lintegral_neg_moment_subordinator_9B β hβ0 hβ1 μ hμ ((k : ℝ) * β) hq_pos]
      congr 1
      have hdiv_β : (k : ℝ) * β / β = (k : ℝ) := mul_div_cancel_right₀ (k : ℝ) hβne
      have hΓ1 : Real.Gamma ((k : ℝ) + 1) = (k : ℝ) * Real.Gamma (k : ℝ) :=
        Real.Gamma_add_one hk_pos.ne'
      have hΓ2 : Real.Gamma ((k : ℝ) * β + 1) = ((k : ℝ) * β) * Real.Gamma ((k : ℝ) * β) :=
        Real.Gamma_add_one hq_pos.ne'
      have hΓk_ne : Real.Gamma ((k : ℝ) * β) ≠ 0 := (Real.Gamma_pos_of_pos hq_pos).ne'
      have hΓk1_ne : Real.Gamma (β * (k : ℝ) + 1) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      rw [hdiv_β, ← Real.Gamma_nat_eq_factorial k, hΓ1, mul_comm β (k : ℝ), hΓ2]
      field_simp
  -- 2. Integrability & value of each Taylor summand `((-y * r)^k / k!) * M_β(r)`
  have hterm_int : ∀ k : ℕ,
      IntegrableOn (fun r : ℝ => ((-y * r) ^ k / (k.factorial : ℝ)) * mainardiWright β r)
        (Set.Ioi 0) volume ∧
      ∫ r in Set.Ioi (0 : ℝ), ((-y * r) ^ k / (k.factorial : ℝ)) * mainardiWright β r =
        (-y) ^ k / Real.Gamma (β * (k : ℝ) + 1) := by
    intro k
    have hnonneg_k : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ r ^ k * mainardiWright β r :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
        have hr0 : 0 < r := hr
        exact mul_nonneg (pow_nonneg hr0.le k) (hMW_nonneg r hr0)
    have hInt_base : IntegrableOn (fun r : ℝ => r ^ k * mainardiWright β r) (Set.Ioi 0) volume := by
      refine ⟨((continuous_pow k).mul hMW_cont).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hnonneg_k, hMW_moment_lint k]
      exact ENNReal.ofReal_lt_top
    have hval_base : ∫ r in Set.Ioi (0 : ℝ), r ^ k * mainardiWright β r =
        (k.factorial : ℝ) / Real.Gamma (β * (k : ℝ) + 1) := by
      have h := ofReal_integral_eq_lintegral_ofReal hInt_base hnonneg_k
      rw [hMW_moment_lint k] at h
      have hΓpos : 0 < Real.Gamma (β * (k : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnonneg_k)
        (div_nonneg (Nat.cast_nonneg k.factorial) hΓpos.le)).mp h
    have hrew : (fun r : ℝ => ((-y * r) ^ k / (k.factorial : ℝ)) * mainardiWright β r) =
        fun r : ℝ => ((-y) ^ k / (k.factorial : ℝ)) * (r ^ k * mainardiWright β r) := by
      funext r; rw [mul_pow]; ring
    rw [hrew]
    refine ⟨hInt_base.const_mul ((-y) ^ k / (k.factorial : ℝ)), ?_⟩
    rw [integral_const_mul, hval_base]
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hΓne : Real.Gamma (β * (k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp
  -- 3. Integrability of the positive-exponential majorant `exp (y * r) * M_β(r)` via `lintegral_tsum`
  have hsum_pos : Summable (fun k : ℕ => y ^ k / Real.Gamma (β * (k : ℝ) + 1)) :=
    summable_pow_div_gamma_9B β y hβ0 hy
  have hInt_dom : IntegrableOn (fun r : ℝ => Real.exp (y * r) * mainardiWright β r)
      (Set.Ioi 0) volume := by
    have hnonneg_dom : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        0 ≤ Real.exp (y * r) * mainardiWright β r :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
        have hr0 : 0 < r := hr
        exact mul_nonneg (Real.exp_pos (y * r)).le (hMW_nonneg r hr0)
    refine ⟨((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      hMW_cont).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnonneg_dom]
    have hrew_r : ∀ r ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (y * r) * mainardiWright β r) =
        ∑' k : ℕ, ENNReal.ofReal (y ^ k / (k.factorial : ℝ)) *
          ENNReal.ofReal (r ^ k * mainardiWright β r) := by
      intro r hr; have hr0 : 0 < r := hr
      have hexp := hasSum_pow_div_factorial_exp_9B (y * r)
      rw [← hexp.tsum_eq, mul_comm (∑' k : ℕ, (y * r) ^ k / (k.factorial : ℝ)),
        ENNReal.ofReal_mul (hMW_nonneg r hr0),
        ENNReal.ofReal_tsum_of_nonneg
          (fun k => div_nonneg (pow_nonneg (mul_nonneg hy.le hr0.le) k) (Nat.cast_nonneg k.factorial))
          hexp.summable,
        ← ENNReal.tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [← ENNReal.ofReal_mul (hMW_nonneg r hr0),
        ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hy.le k) (Nat.cast_nonneg k.factorial)),
        mul_pow]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hrew_r, lintegral_tsum]
    · have hterm_eval : ∀ k : ℕ,
          ∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (y ^ k / (k.factorial : ℝ)) *
              ENNReal.ofReal (r ^ k * mainardiWright β r) =
          ENNReal.ofReal (y ^ k / Real.Gamma (β * (k : ℝ) + 1)) := by
        intro k
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hMW_moment_lint k,
          ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hy.le k) (Nat.cast_nonneg k.factorial))]
        congr 1
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hΓne : Real.Gamma (β * (k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
        field_simp
      simp_rw [hterm_eval]
      rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun k => div_nonneg (pow_nonneg hy.le k)
              (Real.Gamma_pos_of_pos (by positivity : 0 < β * (k : ℝ) + 1)).le)
            hsum_pos]
      exact ENNReal.ofReal_lt_top
    · intro k
      exact (measurable_const.mul (ENNReal.measurable_ofReal.comp
        ((continuous_pow k).mul hMW_cont).measurable)).aemeasurable
  have hInt_MW_exp : IntegrableOn (fun r : ℝ => mainardiWright β r * Real.exp (-y * r))
      (Set.Ioi 0) volume := by
    refine hInt_dom.mono' ((hMW_cont.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
    have hr0 : 0 < r := hr
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hMW_nonneg r hr0) (Real.exp_pos (-y * r)).le),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (hMW_nonneg r hr0)
  -- 4. Exact `K = 0` identity via Dominated Convergence
  have hML_eq : FractionalCalc.mittagLeffler β 1 (-y) =
      ∫ r in Set.Ioi (0 : ℝ), mainardiWright β r * Real.exp (-y * r) := by
    have hsum_neg : Summable (fun k : ℕ => (-y) ^ k / Real.Gamma (β * (k : ℝ) + 1)) := by
      refine Summable.of_norm (hsum_pos.congr fun k => ?_)
      have hΓpos : 0 < Real.Gamma (β * (k : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos hy, abs_of_pos hΓpos]
    have htend_int : Tendsto (fun N : ℕ =>
        ∫ r in Set.Ioi (0 : ℝ),
          ∑ k ∈ Finset.range N, ((-y * r) ^ k / (k.factorial : ℝ)) * mainardiWright β r)
        atTop (nhds (∫ r in Set.Ioi (0 : ℝ), mainardiWright β r * Real.exp (-y * r))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun r => Real.exp (y * r) * mainardiWright β r)
        (fun N => (integrable_finsetSum (Finset.range N) fun k _ =>
          (hterm_int k).1).aestronglyMeasurable)
        hInt_dom
        (fun N => ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_)
      · have hr0 : 0 < r := hr
        rw [← Finset.sum_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hMW_nonneg r hr0)]
        have hsum_le : |∑ k ∈ Finset.range N, (-y * r) ^ k / (k.factorial : ℝ)| ≤ Real.exp (y * r) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => by
            rw [abs_div, abs_pow,
              show |-y * r| = y * r by
                rw [show -y * r = -(y * r) by ring, abs_neg, abs_of_pos (mul_pos hy hr0)],
              abs_of_nonneg (Nat.cast_nonneg k.factorial)]))
            (Real.sum_le_exp_of_nonneg (mul_nonneg hy.le hr0.le) N))
        exact mul_le_mul_of_nonneg_right hsum_le (hMW_nonneg r hr0)
      · simp_rw [← Finset.sum_mul]
        rw [mul_comm (mainardiWright β r)]
        exact (hasSum_pow_div_factorial_exp_9B (-y * r)).tendsto_sum_nat.mul_const (mainardiWright β r)
    have htend_ML : Tendsto (fun N : ℕ =>
        ∫ r in Set.Ioi (0 : ℝ),
          ∑ k ∈ Finset.range N, ((-y * r) ^ k / (k.factorial : ℝ)) * mainardiWright β r)
        atTop (nhds (FractionalCalc.mittagLeffler β 1 (-y))) := by
      refine hsum_neg.hasSum.tendsto_sum_nat.congr fun N => ?_
      rw [integral_finsetSum (Finset.range N) fun k _ => (hterm_int k).1]
      exact Finset.sum_congr rfl fun k _ => (hterm_int k).2.symm
    exact tendsto_nhds_unique htend_ML htend_int
  -- 5. Subtract the `K`-term polynomial to obtain both integrability and the full identity
  have hpoly_term : ∀ n : ℕ,
      IntegrableOn (fun r : ℝ =>
        ((-r) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))) *
          Real.exp (-y * r)) (Set.Ioi 0) volume ∧
      ∫ r in Set.Ioi (0 : ℝ),
        ((-r) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))) *
          Real.exp (-y * r) =
        ((-1 : ℝ) ^ n / Real.Gamma (1 - β * ((n : ℝ) + 1))) * y ^ (-((n : ℝ) + 1)) := by
    intro n
    let c_n : ℝ := (-1 : ℝ) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))
    have hrew : (fun r : ℝ =>
          ((-r) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))) *
            Real.exp (-y * r)) =
        fun r : ℝ => c_n * (r ^ n * Real.exp (-y * r)) := by
      funext r; dsimp only [c_n]; rw [show -r = (-1 : ℝ) * r by ring, mul_pow]; ring
    rw [hrew]
    have hbase := integral_pow_mul_exp_neg_mul_9B n y hy
    refine ⟨hbase.1.const_mul c_n, ?_⟩
    rw [integral_const_mul, hbase.2]
    dsimp only [c_n]
    by_cases hΓ0 : Real.Gamma (1 - β * ((n : ℝ) + 1)) = 0
    · simp [hΓ0]
    · have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp
  have hInt_poly : IntegrableOn (fun r : ℝ =>
      ∑ n ∈ Finset.range K,
        ((-r) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))) *
          Real.exp (-y * r)) (Set.Ioi 0) volume :=
    integrable_finsetSum (Finset.range K) fun n _ => (hpoly_term n).1
  have hfun_eq : (fun r : ℝ => mainardiWrightRemainder β K r * Real.exp (-y * r)) =
      fun r : ℝ => mainardiWright β r * Real.exp (-y * r) -
        ∑ n ∈ Finset.range K,
          ((-r) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))) *
            Real.exp (-y * r) := by
    funext r; unfold mainardiWrightRemainder; rw [sub_mul, Finset.sum_mul]
  have hInt_rem : IntegrableOn (fun r : ℝ => mainardiWrightRemainder β K r * Real.exp (-y * r))
      (Set.Ioi 0) volume := by
    rw [hfun_eq]
    exact hInt_MW_exp.sub hInt_poly
  have hEq : FractionalCalc.mittagLeffler β 1 (-y) -
      ∑ j ∈ Finset.Icc 1 K,
        ((-1 : ℝ) ^ (j - 1) / Real.Gamma (1 - β * (j : ℝ))) * y ^ (-(j : ℝ)) =
      ∫ r in Set.Ioi (0 : ℝ), mainardiWrightRemainder β K r * Real.exp (-y * r) := by
    rw [hfun_eq, integral_sub hInt_MW_exp hInt_poly, ← hML_eq,
      integral_finsetSum (Finset.range K) fun n _ => (hpoly_term n).1,
      sum_Icc_one_eq_sum_range_succ_9B]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [(hpoly_term n).2]
    push_cast
    simp
  exact ⟨hInt_rem, hEq⟩

end FractionalTorusHeatTrace

open MeasureTheory

theorem solution
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (K : ℕ) (y : ℝ) (hy : 0 < y) :
    IntegrableOn (fun r : ℝ => FractionalTorusHeatTrace.mainardiWrightRemainder β K r * Real.exp (-y * r))
      (Set.Ioi 0) volume ∧
    FractionalCalc.mittagLeffler β 1 (-y) -
      ∑ j ∈ Finset.Icc 1 K,
        ((-1 : ℝ) ^ (j - 1) / Real.Gamma (1 - β * (j : ℝ))) * y ^ (-(j : ℝ)) =
      ∫ r in Set.Ioi (0 : ℝ), FractionalTorusHeatTrace.mainardiWrightRemainder β K r * Real.exp (-y * r) ∂volume := by
  exact FractionalTorusHeatTrace.mittagLeffler_subtracted_laplace_representation_proof β hβ0 hβ1 K y hy