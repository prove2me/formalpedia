-- Prove2me | solution 1 for GRH.fixed_character_reciprocal_control_in_a_logarithmic_zero_free_region
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T11:33:13.273803+00:00
-- url     : https://prove2.me/submissions/806c54d8-5669-4d04-97f5-599aefb7f7d9

import Theorems.hex_cf.hex_5f.Thm_SWPort_Davenport_zero_free_region
import Theorems.hex_88.hex_49.Thm_SWPort_Davenport_logDeriv_LFunction_region_bound
import Definitions.hex_62.hex_b3.Def_SWPort_001
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open DirichletCharacter SWPort.Davenport Complex Set MeasureTheory intervalIntegral
open scoped Interval Classical
noncomputable section

private def height (q : ℕ) (t : ℝ) : ℝ := (q:ℝ)*(|t|+2)

private theorem height_two (q : ℕ) [NeZero q] (t : ℝ) : 2 ≤ height q t := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  unfold height
  nlinarith [abs_nonneg t,mul_nonneg (show 0≤(q:ℝ)-1 by linarith) (show 0≤|t|+2 by positivity)]

private theorem height_log (q : ℕ) [NeZero q] (t : ℝ) : 1/2 ≤ Real.log (height q t) := by
  have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  have hh' := Real.log_le_log (by norm_num : (0:ℝ)<2) (height_two q t)
  norm_num at hh;linarith

private theorem region_mono {q : ℕ} [NeZero q] {a b : ℝ} (hab : a ≤ b) {s : ℂ}
    (hs : InRegion a q s) : InRegion b q s := by
  change 1-b/Real.log (height q s.im) ≤ s.re
  change 1-a/Real.log (height q s.im) ≤ s.re at hs
  linarith [div_le_div_of_nonneg_right hab (show 0≤Real.log (height q s.im) by linarith [height_log q s.im])]

private theorem noExceptional (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ h : ℝ, 0<h ∧ IsExceptionalSet h χ ∅ := by
  obtain ⟨c,hc,hall⟩ := SWPort.Davenport.zero_free_region
  obtain ⟨E,he,_⟩ := hall q χ
  rcases Set.eq_empty_or_nonempty E with h | ⟨z,hz⟩
  · exact ⟨c,hc,h ▸ he⟩
  · obtain ⟨hz0,_,hz1,_⟩ := he.2.1 z hz
    let L := Real.log (height q 0)
    have hL : 0<L := by dsimp [L];linarith [height_log q 0]
    let h := min c ((1-z.re)*L/2)
    have hh : 0<h := lt_min hc (by have := sub_pos.mpr hz1; positivity)
    refine ⟨h,hh,Set.subsingleton_empty,by simp,?_⟩
    intro s hs hsreg _
    apply he.2.2 s hs (region_mono (min_le_left _ _) hsreg)
    intro hse
    have eq := he.1 hse hz
    subst s
    change 1-h/Real.log (height q z.im) ≤ z.re at hsreg
    rw [hz0] at hsreg
    have hdiv : 1-z.re ≤ h/L := by linarith
    have hmul := (le_div_iff₀ hL).1 hdiv
    have hcap : h≤(1-z.re)*L/2 := min_le_right _ _
    nlinarith [mul_pos (sub_pos.mpr hz1) hL]

private def regInv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  if χ=1 then (s-1)/LFunctionTrivChar₁ q s else (χ.LFunction s)⁻¹

private theorem regInv_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : s ≠ 1) : regInv χ s = (χ.LFunction s)⁻¹ := by
  classical
  unfold regInv
  split_ifs with h
  · subst χ
    rw [LFunctionTrivChar₁,Function.update_of_ne hs]
    change (s-1)/((s-1)*LFunction (1:DirichletCharacter ℂ q) s) = _
    rw [← div_div,div_self (sub_ne_zero.mpr hs),one_div]
  · rfl

private def twist {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ n * (ArithmeticFunction.moebius n : ℂ)

private theorem twistBound {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖twist χ n‖ ≤ 1 := by
  have hm : ‖(ArithmeticFunction.moebius n:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)
  rw [twist,norm_mul]
  simpa using mul_le_mul (χ.norm_le_one _) hm (norm_nonneg _) zero_le_one

private theorem asSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) : regInv χ s = LSeries (twist χ) s := by
  have hs1 : s≠1 := by rintro rfl;norm_num at hs
  rw [regInv_eq χ hs1,χ.LFunction_eq_LSeries hs]
  have h := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  change LSeries (fun n : ℕ => χ n) s * LSeries (twist χ) s = 1 at h
  exact (inv_eq_of_mul_eq_one_right h)

private theorem regular {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {h : ℝ} (he : IsExceptionalSet h χ ∅) {s : ℂ} (hs : InRegion h q s) :
    DifferentiableAt ℂ (regInv χ) s := by
  classical
  by_cases hc : χ=1
  · subst χ
    have hn : LFunctionTrivChar₁ q s ≠ 0 := by
      rcases eq_or_ne s 1 with rfl | h1
      · exact LFunctionTrivChar₁_apply_one_ne_zero q
      · rw [LFunctionTrivChar₁,Function.update_of_ne h1]
        exact mul_ne_zero (sub_ne_zero.mpr h1) (he.2.2 s h1 hs (by simp))
    rw [show regInv (1:DirichletCharacter ℂ q) = (fun z : ℂ => (z-1)/LFunctionTrivChar₁ q z) from funext fun _ => if_pos rfl]
    exact
      ((differentiableAt_id.sub_const 1).div (differentiable_LFunctionTrivChar₁ q s) hn)
  · have hn : χ.LFunction s ≠ 0 := by
      rcases eq_or_ne s 1 with rfl | h1
      · exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hc) (by norm_num)
      · exact he.2.2 s h1 hs (by simp)
    rw [show regInv χ = (χ.LFunction)⁻¹ from funext fun _ => if_neg hc]
    exact ((χ.differentiableAt_LFunction s (Or.inr hc)).inv hn)

-- Integral test for the absolute Dirichlet series on the initial line.
private theorem g_sum_rpow_le {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    ∑ i ∈ Finset.range M, (i : ℝ) ^ (-1 - δ) ≤ 1 + 1 / δ := by
  have hδ' : 0 ≤ 1 / δ := by positivity
  have hexp : (-1 - δ) ≠ 0 := by linarith
  rcases M with _ | M
  · simp; positivity
  rcases M with _ | a
  · simp [Real.zero_rpow hexp]; positivity
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.cast_zero, Nat.cast_one, Real.one_rpow, zero_add, Real.zero_rpow hexp, add_zero]
  -- the tail `∑_{i < a} (i+2)^(-1-δ)` is bounded by the integral `∫_1^{1+a} x^(-1-δ)`
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-1 - δ)) (Icc 1 (1 + (a : ℝ))) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
  have hint := hanti.sum_le_integral
  have hI : ∫ x in (1 : ℝ)..(1 + (a : ℝ)), x ^ (-1 - δ)
      = ((1 + (a : ℝ)) ^ (-1 - δ + 1) - (1 : ℝ) ^ (-1 - δ + 1)) / (-1 - δ + 1) := by
    apply integral_rpow
    right
    refine ⟨by linarith, ?_⟩
    rw [Set.uIcc_of_le (by linarith)]
    intro h
    linarith [h.1]
  have hle : ((1 + (a : ℝ)) ^ (-1 - δ + 1) - (1 : ℝ) ^ (-1 - δ + 1)) / (-1 - δ + 1) ≤ 1 / δ := by
    rw [Real.one_rpow, show (-1 - δ + 1) = -δ by ring]
    have h0 : 0 ≤ (1 + (a : ℝ)) ^ (-δ) := Real.rpow_nonneg (by positivity) _
    rw [div_le_iff_of_neg (by linarith)]
    have : 1 / δ * (-δ) = -1 := by field_simp
    rw [this]
    linarith
  have hsum : ∑ i ∈ Finset.range a, ((i : ℝ) + 1 + 1) ^ (-1 - δ)
      = ∑ i ∈ Finset.range a, (fun x : ℝ => x ^ (-1 - δ)) (1 + ((i + 1 : ℕ) : ℝ)) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only
    congr 1
    push_cast
    ring
  have key : ∑ i ∈ Finset.range a, ((i : ℝ) + 1 + 1) ^ (-1 - δ) ≤ 1 / δ := by
    rw [hsum]
    exact hint.trans (hI ▸ hle)
  push_cast
  linarith

private theorem rightBound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} {δ : ℝ} (hδ : 0<δ) (hs : 1+δ ≤ s.re) : ‖regInv χ s‖ ≤ 1+1/δ := by
  have hs1 : 1<s.re := by linarith
  have hsum := LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => twistBound χ n) hs1
  rw [asSeries χ hs1]
  calc ‖∑' n : ℕ, LSeries.term (twist χ) s n‖ ≤ ∑' n, ‖LSeries.term (twist χ) s n‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ _ := by
      apply Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _)
      intro M
      apply le_trans _ (g_sum_rpow_le hδ M)
      apply Finset.sum_le_sum
      intro n _
      rw [LSeries.norm_term_eq]
      split_ifs with hn
      · positivity
      · have hn0 : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
        calc ‖twist χ n‖/(n:ℝ)^s.re ≤ 1/(n:ℝ)^(1+δ) :=
              div_le_div₀ zero_le_one (twistBound χ n) (by positivity) (Real.rpow_le_rpow_of_exponent_le hn1 hs)
          _ = _ := by rw [show -1-δ=-(1+δ) by ring,Real.rpow_neg hn0.le,one_div]

-- Grönwall on the horizontal segment from the line of absolute convergence.
private theorem moveLeft {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t p u A : ℝ) (hu : 0≤u)
    (hn : ∀ x ∈ Set.Icc 0 u, χ.LFunction (⟨p-x,t⟩ : ℂ) ≠ 0 ∧ (⟨p-x,t⟩ : ℂ) ≠ 1)
    (hb : ∀ x ∈ Set.Icc 0 u,
      ‖deriv χ.LFunction (⟨p-x,t⟩ : ℂ)/χ.LFunction (⟨p-x,t⟩ : ℂ)‖ ≤ A) :
    ‖(χ.LFunction (⟨p-u,t⟩ : ℂ))⁻¹‖ ≤ ‖(χ.LFunction (⟨p,t⟩ : ℂ))⁻¹‖ * Real.exp (A*u) := by
  let z := fun x : ℝ => (⟨p-x,t⟩:ℂ)
  let f := fun x : ℝ => (χ.LFunction (z x))⁻¹
  let f' := fun x : ℝ => (deriv χ.LFunction (z x)/χ.LFunction (z x))*f x
  have hh (x : ℝ) (hx : x ∈ Set.Icc 0 u) : HasDerivAt f (f' x) x := by
    have h := hn x hx
    have he (y : ℝ) : (⟨p,t⟩:ℂ)-(y:ℂ) = z y :=
      Complex.ext (by simp [z]) (by simp [z])
    have hL := (χ.differentiableAt_LFunction (z x) (Or.inl h.2)).hasDerivAt
    have hinv := hL.inv h.1
    rw [← he x] at hinv
    have hmap : HasDerivAt (fun y : ℂ => (⟨p,t⟩:ℂ)-y) (-1) (x:ℂ) := by
      simpa using (hasDerivAt_id (x:ℂ)).const_sub (⟨p,t⟩:ℂ)
    have hcomp := (hinv.comp (x:ℂ) hmap).comp_ofReal
    have hfn : (fun y : ℝ => (((χ.LFunction)⁻¹) ∘ (fun b : ℂ => (⟨p,t⟩:ℂ)-b)) (y:ℂ)) = f := by
      funext y;simp only [Function.comp_apply,he,f,Pi.inv_apply]
    rw [hfn,he x] at hcomp
    convert! hcomp using 1
    dsimp [f',f];field_simp [h.1]
  have cont : ContinuousOn f (Set.Icc 0 u) := fun x hx => (hh x hx).continuousAt.continuousWithinAt
  have bound (x : ℝ) (hx : x ∈ Set.Ico 0 u) : ‖f' x‖ ≤ A*‖f x‖+0 := by
    dsimp only [f'];rw [norm_mul,add_zero];exact mul_le_mul_of_nonneg_right (hb x ⟨hx.1,hx.2.le⟩) (norm_nonneg _)
  have hh' := norm_le_gronwallBound_of_norm_deriv_right_le cont
    (fun x hx => (hh x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt) (le_refl ‖f 0‖) bound u ⟨hu,le_rfl⟩
  simpa [gronwallBound_ε0,f,z] using hh'

set_option maxHeartbeats 1600000 in
theorem solution (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ G : ℂ → ℂ, (∀ s : ℂ, 1<s.re →
      G s = LSeries (fun n : ℕ => χ n * (ArithmeticFunction.moebius n : ℂ)) s) ∧
    ∃ d : ℝ, 0<d ∧ d≤1/8 ∧ ∃ C : ℝ, 0≤C ∧
      ∀ s : ℂ, 1-d/Real.log ((q:ℝ)*(|s.im|+2)) ≤ s.re → s.re≤2 →
        DifferentiableAt ℂ G s ∧ ‖G s‖ ≤ C*Real.sqrt ((q:ℝ)*(|s.im|+2)) := by
  classical
  obtain ⟨h,hh,he⟩ := noExceptional q χ
  obtain ⟨B,hB,hsw⟩ := SWPort.Davenport.logDeriv_LFunction_region_bound h hh
  have hdv := (hsw q χ ∅ he).2
  let A := B+4
  have hA : 0<A := by dsimp [A];linarith
  let d := min (h/4) (min (1/8) (1/(16*A)))
  have hd : 0<d := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hdh : d≤h/4 := min_le_left _ _
  have hd8 : d≤1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hdA : d≤1/(16*A) := (min_le_right _ _).trans (min_le_right _ _)
  have hmult : 2*A*d ≤ 1/4 := by
    have hh' := (le_div_iff₀ (show 0<16*A by positivity)).1 hdA
    linarith only [hh']
  have incl {s : ℂ} (hs : InRegion d q s) : InRegion h q s :=
    region_mono (hdh.trans (by linarith)) hs
  let S := {s : ℂ | 1-d/Real.log (height q s.im) ≤ s.re ∧ s.re≤2 ∧ |s.im|≤1}
  have hdiff (s : ℂ) (hs : InRegion d q s) := regular he (incl hs)
  have slow : ∃ M : ℝ, ∀ s ∈ S, ‖regInv χ s‖ ≤ M := by
    have hhgt (s : ℂ) : 0<Real.log (height q s.im) := by linarith only [height_log q s.im]
    have hht : Continuous (fun s : ℂ => height q s.im) := by unfold height;fun_prop
    have hlog := hht.log (fun s => ne_of_gt (show 0<height q s.im by linarith only [height_two q s.im]))
    have hbd : Continuous (fun s : ℂ => 1-d/Real.log (height q s.im)) :=
      continuous_const.sub (continuous_const.div hlog (fun s => (hhgt s).ne'))
    have hclosed : IsClosed S := (isClosed_le hbd Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter (isClosed_le Complex.continuous_im.abs continuous_const))
    have hbounded : Bornology.IsBounded S := by
      refine isBounded_iff_forall_norm_le.mpr ⟨3,?_⟩
      intro s hs
      obtain ⟨h1,h2,h3⟩ := hs
      have hfrac : d/Real.log (height q s.im) ≤ 1 := (div_le_one (hhgt s)).2 (by linarith only [hd8,height_log q s.im])
      have hpos : 0 ≤ s.re := by linarith
      exact (Complex.norm_le_abs_re_add_abs_im s).trans (by rw [abs_of_nonneg hpos];linarith)
    exact (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed,hbounded⟩).exists_bound_of_continuousOn
      (fun s hs => (hdiff s hs.1).continuousAt.continuousWithinAt)
  obtain ⟨M,hM⟩ := slow
  let D := 1+4/d
  have hD : 0<D := by dsimp [D];positivity
  refine ⟨regInv χ,fun _ hs => asSeries χ hs,d,hd,hd8,max (max M 0) D,
    le_trans (le_max_right _ _) (le_max_left _ _),?_⟩
  intro s hs hs2
  have hreg : InRegion d q s := hs
  refine ⟨hdiff s hreg,?_⟩
  change ‖regInv χ s‖ ≤ max (max M 0) D * Real.sqrt (height q s.im)
  have hsqrt1 : 1≤Real.sqrt (height q s.im) := Real.one_le_sqrt.mpr (by linarith only [height_two q s.im])
  by_cases ht : |s.im|≤1
  · calc _ ≤ M := hM s ⟨hs,hs2,ht⟩
      _ ≤ max (max M 0) D := (le_max_left _ _).trans (le_max_left _ _)
      _ ≤ _ := le_mul_of_one_le_right ((le_max_right _ _).trans (le_max_left _ _)) hsqrt1
  · let H := height q s.im
    let L := Real.log H
    have hH : 0<H := by dsimp [H];linarith only [height_two q s.im]
    have hLhalf : 1/2≤L := height_log q s.im
    have hL : 0<L := by linarith
    let δ := d/L
    have hδ : 0<δ := div_pos hd hL
    have hδ8 : δ≤1/4 := (div_le_iff₀ hL).2 (by linarith only [hd8,hLhalf])
    have hslo : 1-δ ≤ s.re := hs
    let p := 1+δ
    have hs1 : s≠1 := by rintro rfl;norm_num at ht
    have hquarter : 1≤H^(1/4:ℝ) := Real.one_le_rpow (by dsimp [H];linarith only [height_two q s.im]) (by norm_num)
    have hinit : 1+1/δ ≤ D*H^(1/4:ℝ) := by
      have hh' := Real.log_le_rpow_div hH.le (by norm_num : (0:ℝ)<1/4)
      have hdiv : 1/δ=L/d := by dsimp [δ]; field_simp
      rw [hdiv];dsimp [D];rw [add_mul,one_mul]
      have hlq : L ≤ 4*H^(1/4:ℝ) := by dsimp [L];linarith only [hh']
      have hm := div_le_div_of_nonneg_right hlq hd.le
      linarith only [hm,hquarter,show 4*H^(1/4:ℝ)/d=(4/d)*H^(1/4:ℝ) by ring]
    have hsqr : H^(1/4:ℝ)*H^(1/4:ℝ)=Real.sqrt H := by
      rw [← Real.rpow_add hH,Real.sqrt_eq_rpow];norm_num
    have hhigh : ‖regInv χ s‖ ≤ D*Real.sqrt H := by
      by_cases hp : p ≤ s.re
      · apply (rightBound χ hδ hp).trans
        calc _ ≤ D*H^(1/4:ℝ) := hinit
          _ ≤ (D*H^(1/4:ℝ))*H^(1/4:ℝ) := le_mul_of_one_le_right (by positivity) hquarter
          _ = _ := by rw [mul_assoc,hsqr]
      · let u := p-s.re
        have hu : 0≤u := sub_nonneg.mpr (le_of_not_ge hp)
        have huδ : u≤2*δ := by dsimp [u,p];linarith only [hslo]
        have hr (x : ℝ) (hx : x∈Set.Icc 0 u) : InRegion d q (⟨p-x,s.im⟩:ℂ) := by
          change 1-δ ≤ p-x
          dsimp [u] at hx;linarith only [hx.2,hslo]
        have hn (x : ℝ) (hx : x∈Set.Icc 0 u) :
            χ.LFunction (⟨p-x,s.im⟩:ℂ) ≠ 0 ∧ (⟨p-x,s.im⟩:ℂ) ≠ 1 := by
          have hh1 : (⟨p-x,s.im⟩:ℂ) ≠ 1 := by
            intro e;have e' := congrArg Complex.im e;simp at e';simp [e'] at ht
          exact ⟨he.2.2 _ hh1 (incl (hr x hx)) (by simp),hh1⟩
        have hder (x : ℝ) (hx : x∈Set.Icc 0 u) :
            ‖deriv χ.LFunction (⟨p-x,s.im⟩:ℂ)/χ.LFunction (⟨p-x,s.im⟩:ℂ)‖ ≤ A*L^2 := by
          let z : ℂ := ⟨p-x,s.im⟩
          have hz : (3/4:ℝ) ≤ z.re := by
            have h1 := hr x hx
            change 1-δ ≤ p-x at h1
            change 3/4 ≤ p-x
            linarith only [h1,hδ8]
          have raw := hdv z (region_mono hdh (hr x hx)) hz (hn x hx).2 (by simp)
          have hh' : ‖deriv χ.LFunction z/χ.LFunction z + (if χ=1 then 1/(z-1) else 0)‖ ≤ B*L^2 := by
            simpa [z,L,H,height] using raw
          have hpole : ‖(if χ=1 then 1/(z-1) else (0:ℂ))‖ ≤ 1 := by
            split_ifs
            · have hh0 := Complex.abs_im_le_norm (z-1)
              have hh1 : 1 ≤ ‖z-1‖ := by
                have him : (z-1).im=s.im := by simp [z]
                rw [him] at hh0;linarith [lt_of_not_ge ht]
              rw [norm_div,norm_one];exact (div_le_one (by linarith)).2 (by linarith)
            · simp
          have hmain := norm_le_norm_sub_add (deriv χ.LFunction z/χ.LFunction z)
            (-(if χ=1 then 1/(z-1) else (0:ℂ)))
          rw [sub_neg_eq_add,norm_neg] at hmain
          change ‖deriv χ.LFunction z/χ.LFunction z‖ ≤ (B+4)*L^2
          nlinarith only [hmain,hh',hpole,mul_nonneg (show 0≤L-1/2 by linarith only [hLhalf]) (show 0≤L+1/2 by linarith only [hLhalf])]
        have hmm := moveLeft χ s.im p u (A*L^2) hu hn hder
        have hend : (⟨p-u,s.im⟩:ℂ)=s := Complex.ext (by simp [u]) rfl
        have hstart : (⟨p,s.im⟩:ℂ)≠1 := by intro hh';have hz := congrArg Complex.im hh';simp at hz;simp [hz] at ht
        rw [hend,←regInv_eq χ hs1,←regInv_eq χ hstart] at hmm
        have hstartBound := rightBound χ (s:=(⟨p,s.im⟩:ℂ)) hδ le_rfl
        have hfactor : Real.exp (A*L^2*u) ≤ H^(1/4:ℝ) := by
          rw [Real.rpow_def_of_pos hH];apply Real.exp_le_exp.mpr
          calc _ ≤ A*L^2*(2*δ) := mul_le_mul_of_nonneg_left huδ (by positivity)
            _ = (2*A*d)*L := by dsimp [δ];field_simp
            _ ≤ _ := by convert! mul_le_mul_of_nonneg_right hmult hL.le using 1; dsimp [L]; ring
        apply hmm.trans
        calc _ ≤ (D*H^(1/4:ℝ))*H^(1/4:ℝ) := mul_le_mul (hstartBound.trans hinit) hfactor (Real.exp_pos _).le (by positivity)
          _ = _ := by rw [mul_assoc,hsqr]
    exact hhigh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
