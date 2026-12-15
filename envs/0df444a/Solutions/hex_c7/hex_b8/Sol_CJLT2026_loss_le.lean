-- Prove2me | solution 1 for CJLT2026.loss_le
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T19:30:29.971313+00:00
-- url     : https://prove2.me/submissions/ae50b089-2910-4134-8f57-802c88fb4ba1

import Definitions.hex_92.hex_67.Def_CJLT2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace CJLT2026

open Real MeasureTheory

theorem e2_pos : (0 : ℝ) < exp (-2) := exp_pos _

theorem e2_lt_one : exp (-2) < (1 : ℝ) := by
  have h := Real.exp_lt_exp.2 (show (-2 : ℝ) < 0 by norm_num)
  rwa [Real.exp_zero] at h

/-- `log (1/y) ≤ 2` exactly when `y ≥ e^{-2}` (for `y > 0`). -/
theorem logInv_le_two {y : ℝ} (hy : exp (-2) ≤ y) : log (1 / y) ≤ 2 := by
  have hy0 : 0 < y := lt_of_lt_of_le e2_pos hy
  rw [one_div, log_inv]
  have : -2 ≤ log y := by rw [← log_exp (-2)]; exact log_le_log e2_pos hy
  linarith

theorem logInv_nonneg {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) : 0 ≤ log (1 / y) := by
  rw [one_div, log_inv]
  have := log_nonpos hy0.le hy1
  linarith

theorem fPhi_hasDerivAt {y : ℝ} (hy : 0 < y) (hden : log (1 / y) < 4) :
    HasDerivAt (fun y : ℝ => y * log (1 / y) / (4 - log (1 / y)))
      (-((2 - log (1 / y)) ^ 2 / (4 - log (1 / y)) ^ 2)) y := by
  have e : (fun y : ℝ => y * log (1 / y) / (4 - log (1 / y))) =
      fun y : ℝ => y * (-log y) / (4 + log y) := by
    funext x; rw [one_div, log_inv]; ring_nf
  rw [e]
  have hl : HasDerivAt log y⁻¹ y := hasDerivAt_log hy.ne'
  have hnum : HasDerivAt (fun x : ℝ => x * (-log x)) (1 * (-log y) + y * (-y⁻¹)) y :=
    (hasDerivAt_id y).mul hl.neg
  have hden' : HasDerivAt (fun x : ℝ => 4 + log x) (y⁻¹) y := by
    simpa using hl.const_add 4
  have hne : 4 + log y ≠ 0 := by
    rw [one_div, log_inv] at hden; intro h; linarith
  refine (hnum.div hden' hne).congr_deriv ?_
  rw [one_div, log_inv, show (2 : ℝ) - -log y = 2 + log y by ring,
    show (4 : ℝ) - -log y = 4 + log y by ring]
  field_simp
  ring

theorem Phi_eq_of_lt {y : ℝ} (h : y < exp (-2)) : Phi y = exp (-2) := by
  simp [Phi, h]

theorem Phi_eq_of_ge {y : ℝ} (h : exp (-2) ≤ y) :
    Phi y = y * log (1 / y) / (4 - log (1 / y)) := by
  simp [Phi, not_lt.2 h]

theorem PhiDeriv_eq_of_ge {y : ℝ} (h : exp (-2) ≤ y) :
    PhiDeriv y = -((2 - log (1 / y)) ^ 2 / (4 - log (1 / y)) ^ 2) := by
  simp [PhiDeriv, not_lt.2 h]

theorem logInv_e2 : log (1 / exp (-2)) = 2 := by
  rw [one_div, log_inv, log_exp]; norm_num

theorem Phi_values : Phi (exp (-2)) = exp (-2) ∧ Phi 1 = 0 := by
  constructor
  · rw [Phi_eq_of_ge le_rfl, logInv_e2]; ring
  · rw [Phi_eq_of_ge e2_lt_one.le]; simp

theorem PhiDeriv_e2 : PhiDeriv (exp (-2)) = 0 := by
  rw [PhiDeriv_eq_of_ge le_rfl, logInv_e2]; norm_num

theorem Phi_hasDerivAt (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt Phi (PhiDeriv y) y := by
  rcases lt_trichotomy y (exp (-2)) with h | h | h
  · -- constant region
    have hev : Phi =ᶠ[nhds y] fun _ => exp (-2) := by
      filter_upwards [Iio_mem_nhds h] with x hx
      exact Phi_eq_of_lt hx
    rw [show PhiDeriv y = 0 by simp [PhiDeriv, h]]
    exact (hasDerivAt_const y (exp (-2))).congr_of_eventuallyEq hev
  · subst h
    have hL : HasDerivWithinAt Phi (PhiDeriv (exp (-2))) (Set.Iic (exp (-2))) (exp (-2)) := by
      rw [PhiDeriv_e2]
      refine (hasDerivWithinAt_const (exp (-2)) _ (exp (-2))).congr (fun x hx => ?_) ?_
      · rcases lt_or_eq_of_le (Set.mem_Iic.1 hx) with h' | h'
        · exact Phi_eq_of_lt h'
        · rw [h']; exact Phi_values.1
      · exact Phi_values.1
    have hR : HasDerivWithinAt Phi (PhiDeriv (exp (-2))) (Set.Ici (exp (-2))) (exp (-2)) := by
      rw [PhiDeriv_eq_of_ge le_rfl]
      refine (fPhi_hasDerivAt e2_pos (by rw [logInv_e2]; norm_num)).hasDerivWithinAt.congr
        (fun x hx => Phi_eq_of_ge hx) (Phi_eq_of_ge le_rfl)
    have := hL.union hR
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
    exact this
  · have hy0 : 0 < y := lt_trans e2_pos h
    have hev : Phi =ᶠ[nhds y] fun x => x * log (1 / x) / (4 - log (1 / x)) := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      exact Phi_eq_of_ge (le_of_lt hx)
    rw [PhiDeriv_eq_of_ge h.le]
    have h4 : log (1 / y) < 4 := by linarith [logInv_le_two h.le]
    exact (fPhi_hasDerivAt hy0 h4).congr_of_eventuallyEq hev

theorem PhiDeriv_nonpos (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : PhiDeriv y ≤ 0 := by
  have _hy := hy
  unfold PhiDeriv
  split_ifs
  · exact le_rfl
  · have : 0 ≤ (2 - log (1 / y)) ^ 2 / (4 - log (1 / y)) ^ 2 := by positivity
    linarith

theorem Phi_antitone : AntitoneOn Phi (Set.Icc (exp (-2)) 1) := by
  have hsub : Set.Icc (exp (-2)) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc e2_pos.le le_rfl
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · intro x hx
    exact (Phi_hasDerivAt x (hsub hx)).continuousAt.continuousWithinAt
  · intro x hx
    exact (Phi_hasDerivAt x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(Phi_hasDerivAt x (hsub (interior_subset hx))).deriv]
    exact PhiDeriv_nonpos x (hsub (interior_subset hx))

theorem Phi_bounds (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ Phi y ∧ Phi y ≤ exp (-2) := by
  rcases lt_or_ge y (exp (-2)) with h | h
  · rw [Phi_eq_of_lt h]; exact ⟨e2_pos.le, le_rfl⟩
  · have hy0 : 0 < y := lt_of_lt_of_le e2_pos h
    constructor
    · rw [Phi_eq_of_ge h]
      have h1 := logInv_nonneg hy0 hy.2
      have h2 := logInv_le_two h
      have : 0 < 4 - log (1 / y) := by linarith
      positivity
    · have := Phi_antitone ⟨le_rfl, e2_lt_one.le⟩ ⟨h, hy.2⟩ h
      rwa [Phi_values.1] at this

theorem Phi_footnote (y : ℝ) (hy : y ∈ Set.Icc (exp (-2)) 1) :
    Phi y + 2 * y * sqrt (-PhiDeriv y) = y := by
  have hy0 : 0 < y := lt_of_lt_of_le e2_pos hy.1
  have h1 := logInv_nonneg hy0 hy.2
  have h2 := logInv_le_two hy.1
  rw [Phi_eq_of_ge hy.1, PhiDeriv_eq_of_ge hy.1, neg_neg, ← div_pow,
    Real.sqrt_sq (div_nonneg (by linarith) (by linarith))]
  have : 4 - log (1 / y) ≠ 0 := by intro h; linarith
  field_simp
  ring

theorem Phi_key (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    y ≤ Phi y + 2 * y * sqrt (-PhiDeriv y) := by
  rcases lt_or_ge y (exp (-2)) with h | h
  · rw [Phi_eq_of_lt h]
    have : 0 ≤ 2 * y * sqrt (-PhiDeriv y) := by
      have := hy.1; positivity
    linarith
  · rw [Phi_footnote y ⟨h, hy.2⟩]

theorem pointwise_step (y d g : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d) (hg : 0 < g) :
    y * (g - y / d) / g ≤ Phi y + (-PhiDeriv y) * (g * d) := by
  have hp : 0 ≤ -PhiDeriv y := by linarith [PhiDeriv_nonpos y hy]
  have hs : sqrt (-PhiDeriv y) ^ 2 = -PhiDeriv y := Real.sq_sqrt hp
  have hX : 0 < g * d := mul_pos hg hd
  have key := Phi_key y hy
  have eq1 : y * (g - y / d) / g = y - y ^ 2 / (g * d) := by
    field_simp
  have sq : 0 ≤ (y - sqrt (-PhiDeriv y) * (g * d)) ^ 2 / (g * d) := by positivity
  have eq2 : (y - sqrt (-PhiDeriv y) * (g * d)) ^ 2 / (g * d) =
      y ^ 2 / (g * d) + sqrt (-PhiDeriv y) ^ 2 * (g * d) - 2 * y * sqrt (-PhiDeriv y) := by
    field_simp
    ring
  rw [hs] at eq2
  rw [eq1]
  linarith

theorem poaBound_approx : 0.8646 < poaBound ∧ poaBound < 0.8648 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have he : exp (-2) = (exp 1 * exp 1)⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]; norm_num
  have hpos : 0 < exp 1 * exp 1 := by positivity
  unfold poaBound
  rw [he]
  constructor
  · have : (exp 1 * exp 1)⁻¹ < 0.1354 := by
      rw [inv_lt_comm₀ hpos (by norm_num)]
      nlinarith
    linarith
  · have : 0.1352 < (exp 1 * exp 1)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) hpos]
      nlinarith
    linarith

theorem fpa_ge_of_lemmas {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Ω → ℝ) (loss : ℝ → ℝ) (OPT FPA : ℝ) (hM : ∀ ω, 0 ≤ M ω) (hMint : Integrable M P)
    (hOPT : OPT = ∫ ω, M ω ∂P) (hlossint : Integrable (fun ω => loss (M ω)) P)
    (hloss : ∀ v, 0 ≤ v → loss v ≤ exp (-2) * v)
    (hcomp : OPT - FPA ≤ ∫ ω, loss (M ω) ∂P) :
    poaBound * OPT ≤ FPA := by
  have hle : ∫ ω, loss (M ω) ∂P ≤ ∫ ω, exp (-2) * M ω ∂P :=
    integral_mono hlossint (hMint.const_mul _) (fun ω => hloss _ (hM ω))
  rw [integral_const_mul, ← hOPT] at hle
  unfold poaBound
  linarith

theorem PhiDeriv_abs_le (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : |PhiDeriv y| ≤ 1 := by
  unfold PhiDeriv
  split_ifs with h
  · simp
  · have hy0 : 0 < y := lt_of_lt_of_le e2_pos (not_lt.1 h)
    have h1 := logInv_nonneg hy0 hy.2
    have h2 := logInv_le_two (not_lt.1 h)
    have h4 : 0 < 4 - log (1 / y) := by linarith
    rw [abs_neg, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    nlinarith

theorem Phi_lipschitz : LipschitzOnWith 1 Phi (Set.Icc (0 : ℝ) 1) :=
  (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := PhiDeriv)
    (fun x hx => (Phi_hasDerivAt x hx).hasDerivWithinAt)
    (fun x hx => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one]
      exact PhiDeriv_abs_le x hx)

theorem ac_comp_lipschitz {g f : ℝ → ℝ} {K : NNReal} {s : Set ℝ} {a b : ℝ}
    (hg : LipschitzOnWith K g s) (hfs : ∀ x, f x ∈ s)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => g (f x)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  have hK : (0 : ℝ) ≤ K := K.2
  obtain ⟨δ, hδ, h⟩ := hf (ε / (K + 1)) (by positivity)
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  have h1 := h E hE hlen
  calc ∑ i ∈ Finset.range E.1, dist (g (f (E.2 i).1)) (g (f (E.2 i).2))
      ≤ ∑ i ∈ Finset.range E.1, (K : ℝ) * dist (f (E.2 i).1) (f (E.2 i).2) :=
        Finset.sum_le_sum fun i _ => hg.dist_le_mul _ (hfs _) _ (hfs _)
    _ = (K : ℝ) * ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) := by
        rw [Finset.mul_sum]
    _ ≤ (K : ℝ) * (ε / (K + 1)) := mul_le_mul_of_nonneg_left h1.le hK
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

theorem core_bound (B φ : ℝ → ℝ) (bl bh : ℝ) (hbl : 0 ≤ bl)
    (hB01 : ∀ b, 0 ≤ B b ∧ B b ≤ 1)
    (hAC : ∀ c d, bl < c → c < d → AbsolutelyContinuousOnInterval B c d)
    (hBpos : ∀ᵐ b, b ∈ Set.Ioo bl bh → 0 < deriv B b)
    (hφdef : ∀ᵐ b, b ∈ Set.Ioo bl bh → φ b = b + B b / deriv B b)
    (v c bs : ℝ) (hc : bl < c) (hcb : c < bs) (hbsv : bs ≤ v)
    (hS : ∀ b ∈ Set.Ioo bl bs, b ∈ Set.Ioo bl bh ∧ φ b < v ∧ b < φ b)
    (hint : IntervalIntegrable (fun b => B b * max (v - φ b) 0 / (max v (φ b) - b))
      volume c bs) :
    ∫ b in c..bs, B b * max (v - φ b) 0 / (max v (φ b) - b) ≤ exp (-2) * v := by
  have hBI : ∀ x, B x ∈ Set.Icc (0 : ℝ) 1 := fun x => ⟨(hB01 x).1, (hB01 x).2⟩
  have hlin : AbsolutelyContinuousOnInterval (fun b : ℝ => b - v) c bs :=
    (by fun_prop : ContDiff ℝ 1 (fun b : ℝ => b - v)).contDiffOn.absolutelyContinuousOnInterval
  have hHac : AbsolutelyContinuousOnInterval (fun b => (b - v) * Phi (B b)) c bs :=
    hlin.fun_mul (ac_comp_lipschitz Phi_lipschitz hBI (hAC c bs hc hcb))
  have hFTC := hHac.integral_deriv_eq_sub
  have hmono : ∫ b in c..bs, B b * max (v - φ b) 0 / (max v (φ b) - b) ≤
      ∫ b in c..bs, deriv (fun b => (b - v) * Phi (B b)) b := by
    refine intervalIntegral.integral_mono_ae_restrict hcb.le hint hHac.intervalIntegrable_deriv ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hBpos, hφdef, compl_mem_ae_iff.2 (measure_singleton bs)] with b h1 h2 h3 hb
    have hbIoo : b ∈ Set.Ioo bl bs := ⟨lt_of_lt_of_le hc hb.1, lt_of_le_of_ne hb.2 h3⟩
    obtain ⟨hbI, hφv, hbφ⟩ := hS b hbIoo
    have hd := h1 hbI
    have hφe := h2 hbI
    have hdiff : DifferentiableAt ℝ B b := by
      by_contra hnd
      rw [deriv_zero_of_not_differentiableAt hnd] at hd
      exact lt_irrefl _ hd
    have hHd : HasDerivAt (fun b => (b - v) * Phi (B b))
        (1 * Phi (B b) + (b - v) * (PhiDeriv (B b) * deriv B b)) b :=
      ((hasDerivAt_id b).sub_const v).mul ((Phi_hasDerivAt (B b) (hBI b)).comp b
        hdiff.hasDerivAt)
    rw [hHd.deriv, max_eq_left (by linarith : (0 : ℝ) ≤ v - φ b), max_eq_left hφv.le, hφe]
    have key := pointwise_step (B b) (deriv B b) (v - b) (hBI b) hd (by linarith)
    have e1 : v - (b + B b / deriv B b) = (v - b) - B b / deriv B b := by ring
    have e2 : 1 * Phi (B b) + (b - v) * (PhiDeriv (B b) * deriv B b) =
        Phi (B b) + (-PhiDeriv (B b)) * ((v - b) * deriv B b) := by ring
    rw [e1, e2]
    exact key
  rw [hFTC] at hmono
  have hP1 := (Phi_bounds (B bs) (hBI bs)).1
  have hP2 := Phi_bounds (B c) (hBI c)
  have hvc : 0 ≤ v - c := by linarith
  have hc0 : 0 ≤ c := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hbsv) hP1, mul_le_mul_of_nonneg_left hP2.2 hvc,
    mul_nonneg hc0 e2_pos.le]

theorem loss_le_arch (B φ : ℝ → ℝ) (bl bh : ℝ) (hbl : 0 ≤ bl) (hlt : bl < bh)
    (hB01 : ∀ b, 0 ≤ B b ∧ B b ≤ 1) (hBmono : Monotone B)
    (hBright : ∀ b, ContinuousWithinAt B (Set.Ici b) b)
    (hAC : ∀ c d, bl < c → c < d → AbsolutelyContinuousOnInterval B c d)
    (hBpos : ∀ᵐ b, b ∈ Set.Ioo bl bh → 0 < deriv B b)
    (hφmono : MonotoneOn φ (Set.Ioo bl bh))
    (hφgt : ∀ b ∈ Set.Ioo bl bh, b < φ b)
    (hφdef : ∀ᵐ b, b ∈ Set.Ioo bl bh → φ b = b + B b / deriv B b)
    (v : ℝ) (hv : 0 ≤ v) :
    lossFn B φ bl bh v ≤ exp (-2) * v := by
  have _h1 := hBmono
  have _h2 := hBright
  unfold lossFn
  set f : ℝ → ℝ := fun b => B b * max (v - φ b) 0 / (max v (φ b) - b) with hf
  have hrhs : 0 ≤ exp (-2) * v := mul_nonneg e2_pos.le hv
  by_cases hint : IntervalIntegrable f volume bl bh
  swap
  · rw [intervalIntegral.integral_undef hint]; exact hrhs
  set S : Set ℝ := {b | b ∈ Set.Ioo bl bh ∧ φ b < v} with hS
  set T : Set ℝ := insert bl S with hT
  have hTbdd : BddAbove T := ⟨bh, by
    rintro x (rfl | ⟨hx, _⟩)
    · exact hlt.le
    · exact hx.2.le⟩
  have hTne : T.Nonempty := ⟨bl, Set.mem_insert _ _⟩
  set bs := sSup T with hbs
  have hbl_bs : bl ≤ bs := le_csSup hTbdd (Set.mem_insert _ _)
  have hbs_bh : bs ≤ bh := csSup_le hTne (by
    rintro x (rfl | ⟨hx, _⟩)
    · exact hlt.le
    · exact hx.2.le)
  have hbelow : ∀ b ∈ Set.Ioo bl bs, b ∈ Set.Ioo bl bh ∧ φ b < v ∧ b < φ b := by
    intro b hb
    obtain ⟨x, hxT, hbx⟩ := (lt_csSup_iff hTbdd hTne).1 hb.2
    rcases hxT with rfl | ⟨hxI, hxv⟩
    · exact absurd hb.1 (not_lt.2 hbx.le)
    have hbI : b ∈ Set.Ioo bl bh := ⟨hb.1, hbx.trans hxI.2⟩
    exact ⟨hbI, lt_of_le_of_lt (hφmono hbI hxI hbx.le) hxv, hφgt b hbI⟩
  have habove : ∀ b ∈ Set.Ioo bs bh, f b = 0 := by
    intro b hb
    have hbI : b ∈ Set.Ioo bl bh := ⟨lt_of_le_of_lt hbl_bs hb.1, hb.2⟩
    have hvφ : v ≤ φ b := by
      by_contra h
      have : b ≤ bs := le_csSup hTbdd (Or.inr ⟨hbI, lt_of_not_ge h⟩)
      linarith [hb.1]
    simp only [hf]
    rw [max_eq_right (by linarith : v - φ b ≤ 0)]
    simp
  have hsub1 : Set.uIcc bl bs ⊆ Set.uIcc bl bh :=
    Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hbl_bs hbs_bh)
  have hsub2 : Set.uIcc bs bh ⊆ Set.uIcc bl bh :=
    Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hbl_bs hbs_bh) Set.right_mem_uIcc
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hsub1)
    (hint.mono_set hsub2)
  have hzero : ∫ b in bs..bh, f b = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton bh)] with b hb hbI
    rw [Set.uIoc_of_le hbs_bh] at hbI
    exact habove b ⟨hbI.1, lt_of_le_of_ne hbI.2 hb⟩
  rw [← hsplit, hzero, add_zero]
  rcases eq_or_lt_of_le hbl_bs with heq | hlt'
  · rw [← heq, intervalIntegral.integral_same]; exact hrhs
  have hblv : bl < v := by
    obtain ⟨_, hφv, hbφ⟩ := hbelow ((bl + bs) / 2) ⟨by linarith, by linarith⟩
    linarith
  have hbsv : bs ≤ v := csSup_le hTne (by
    rintro x (rfl | ⟨hx, hxv⟩)
    · exact hblv.le
    · linarith [hφgt x hx])
  have hcont := intervalIntegral.continuousOn_primitive_interval' (hint.mono_set hsub1)
    (Set.left_mem_uIcc : bl ∈ Set.uIcc bl bs)
  have htend : Filter.Tendsto (fun c => ∫ x in bl..c, f x) (nhdsWithin bl (Set.Ioi bl))
      (nhds 0) := by
    have h := (hcont bl Set.left_mem_uIcc).mono_of_mem_nhdsWithin
      (by rw [Set.uIcc_of_le hbl_bs]; exact Icc_mem_nhdsGT hlt')
    rw [ContinuousWithinAt, intervalIntegral.integral_same] at h
    exact h
  have hev : ∀ᶠ c in nhdsWithin bl (Set.Ioi bl),
      (∫ x in bl..bs, f x) - exp (-2) * v ≤ ∫ x in bl..c, f x := by
    filter_upwards [Ioo_mem_nhdsGT hlt'] with c hc
    have hc1 : Set.uIcc bl c ⊆ Set.uIcc bl bh :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hc.1.le (hc.2.le.trans hbs_bh))
    have hc2 : Set.uIcc c bs ⊆ Set.uIcc bl bh :=
      Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hc.1.le (hc.2.le.trans hbs_bh))
        (Set.mem_uIcc_of_le hbl_bs hbs_bh)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hc1)
      (hint.mono_set hc2)]
    have := core_bound B φ bl bh hbl hB01 hAC hBpos hφdef v c bs hc.1 hc.2 hbsv hbelow
      (hint.mono_set hc2)
    linarith
  have := ge_of_tendsto htend hev
  linarith

end CJLT2026

open Real MeasureTheory

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open CJLT2026 in
theorem solution (B φ : ℝ → ℝ) (bl bh : ℝ) (hbl : 0 ≤ bl) (hlt : bl < bh)
    (hB01 : ∀ b, 0 ≤ B b ∧ B b ≤ 1) (hBmono : Monotone B)
    (hBright : ∀ b, ContinuousWithinAt B (Set.Ici b) b)
    (hAC : ∀ c d, bl < c → c < d → AbsolutelyContinuousOnInterval B c d)
    (hBpos : ∀ᵐ b, b ∈ Set.Ioo bl bh → 0 < deriv B b)
    (hφmono : MonotoneOn φ (Set.Ioo bl bh))
    (hφgt : ∀ b ∈ Set.Ioo bl bh, b < φ b)
    (hφdef : ∀ᵐ b, b ∈ Set.Ioo bl bh → φ b = b + B b / deriv B b)
    (v : ℝ) (hv : 0 ≤ v) :
    lossFn B φ bl bh v ≤ exp (-2) * v := by
  apply CJLT2026.loss_le_arch <;> assumption
