-- Prove2me | solution 1 for ExponentialClosedness.exponential_closedness_one_variable
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T08:57:03.187824+00:00
-- url     : https://prove2.me/submissions/b196e257-4032-42ab-8693-f3700691452b

import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Definitions.hex_6b.hex_0a.Def_ExponentialClosedness_Defs
import Mathlib.RingTheory.KrullDimension.Field
/-!
# One-variable exponential closedness

For a plane polynomial with a zero off y = 0, a zero-free restriction
f(z) = P(z, exp z) would satisfy f(z)f(-z) = f(0)^2. This follows by
applying Borel–Carathéodory and Cauchy estimates to an entire logarithm.
Interpolation on an infinite fibre of exp then contradicts the given zero.

The ideal step uses the two-dimensional polynomial UFD and the
Nullstellensatz. Multiplicative freeness and rotundity are unnecessary here.
-/

namespace ZilberOne
open Complex Metric

private lemma estimate (M R t b : ℝ) (hM : 0 < M) (hR : 0 < R)
    (ht : t ≤ 2*R) (hb : 0 ≤ b) :
    2*M*t/(4*R-t) + b*(4*R+t)/(4*R-t) ≤ 2*M+3*b := by
  rw [← add_div, div_le_iff₀ (by linarith : 0 < 4*R-t)]
  nlinarith [mul_le_mul_of_nonneg_left ht hM.le, mul_le_mul_of_nonneg_left ht hb]

lemma deriv_constant {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {A : ℝ} (ha : 0 < A) (hb : ∀ z, (g z).re ≤ A*(‖z‖+1)) (x y : ℂ) :
    deriv g x = deriv g y := by
  apply hg.deriv.apply_eq_apply_of_bounded
  rw [isBounded_iff_forall_norm_le]
  refine ⟨10*A+3*‖g 0‖, ?_⟩
  rintro _ ⟨c,rfl⟩
  let R := ‖c‖+1
  have hr : 1 ≤ R := by unfold R; simp
  have hp : 0 < R := by linarith
  let M := A*(4*R+1)
  have hm : 0 < M := by unfold M; positivity
  have hf : Set.MapsTo g (ball 0 (4*R)) {w | w.re ≤ M} := by
    intro w hw
    exact (hb w).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (mem_ball_zero_iff.mp hw).le _) ha.le)
  have hs (z : ℂ) (hz : z ∈ sphere c R) : ‖g z‖ ≤ 2*M+3*‖g 0‖ := by
    have h := mem_sphere_iff_norm.mp hz
    have ht : ‖z‖ ≤ 2*R := by
      have h' := norm_add_le (z-c) c
      rw [sub_add_cancel,h] at h'
      unfold R at *
      linarith
    exact (borelCaratheodory hm hg.differentiableOn hf (by positivity)
      (mem_ball_zero_iff.mpr (by linarith : ‖z‖ < 4*R))).trans
      (estimate M R _ _ hm hp ht (norm_nonneg _))
  apply (norm_deriv_le_of_forall_mem_sphere_norm_le hp hg.diffContOnCl hs).trans
  rw [div_le_iff₀ hp]
  unfold M
  nlinarith [mul_le_mul_of_nonneg_left hr ha.le,
    mul_le_mul_of_nonneg_left hr (norm_nonneg (g 0))]

theorem symmetric {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hn : ∀ z, f z ≠ 0)
    {A : ℝ} (ha : 0 < A) (hb : ∀ z, ‖f z‖ ≤ Real.exp (A*(‖z‖+1))) (z : ℂ) :
    f z * f (-z) = f 0 * f 0 := by
  obtain ⟨g,hg0,hg⟩ := (hf.deriv.div hf hn).isExactOn_univ.with_val_at 0 (log (f 0))
  have hd (w : ℂ) : HasDerivAt g (deriv f w / f w) w := hg w trivial
  have hg' : Differentiable ℂ g := fun w => (hd w).differentiableAt
  have hz (w : ℂ) : HasDerivAt (fun t => f t * exp (-g t)) 0 w := by
    have h := (hf w).hasDerivAt.mul (hd w).neg.cexp
    have heq : deriv f w * exp (-g w) + f w * (exp (-g w) * -(deriv f w / f w)) = 0 := by
      field_simp [hn w]; ring
    rw [Pi.neg_apply, heq] at h
    exact h
  have he (w : ℂ) : exp (g w) = f w := by
    have h := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
      (fun t => (hz t).deriv) w 0
    simp only [hg0, exp_neg, exp_log (hn 0), mul_inv_cancel₀ (hn 0)] at h
    exact ((mul_inv_eq_one₀ (exp_ne_zero _)).mp h).symm
  have bound (w : ℂ) : (g w).re ≤ A*(‖w‖+1) := by
    rw [← Real.exp_le_exp, ← norm_exp, he]
    exact hb w
  have hc (w : ℂ) : HasDerivAt (fun t => g t + g (-t)) 0 w := by
    have h := (hg' w).hasDerivAt.add ((hg' (-w)).hasDerivAt.comp w (hasDerivAt_id' w).neg)
    simp only [deriv_constant hg' ha bound (-w) w, mul_neg, mul_one, add_neg_cancel] at h
    exact h
  have h := is_const_of_deriv_eq_zero (fun t => (hc t).differentiableAt)
    (fun t => (hc t).deriv) z 0
  simpa only [exp_add, he, neg_zero] using congrArg exp h
end ZilberOne

namespace ZilberOne
open ExponentialClosedness MvPolynomial
abbrev S := Fin 1 ⊕ Fin 1
abbrev B := PolyRing 1
noncomputable abbrev Y : B := X (Sum.inr 0)

lemma principal (J : Ideal B) (hj : J.IsPrime) (ha : IsAdditivelyFree J) :
    Submodule.IsPrincipal J := by
  by_cases h : J = ⊥
  · rw [h]; infer_instance
  have hn : ¬J.IsMaximal := by
    intro hm
    obtain ⟨v,hv⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hm
    have e := ha (fun _ => 1) (v (Sum.inl 0)) (by
      rw [hv, mem_vanishingIdeal_singleton_iff, aeval_eq_eval]
      simp)
    exact one_ne_zero (congrFun e 0)
  obtain ⟨M,hm,hjm⟩ := Ideal.exists_le_maximal J hj.ne_top
  have hlt : J < M := lt_of_le_of_ne hjm (fun e => hn (e.symm ▸ hm))
  have hd : ringKrullDim B = 2 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    norm_num [Nat.card_eq_fintype_card]
  have hu := Ideal.height_le_ringKrullDim_of_isPrime (I := M)
  rw [hd] at hu
  have hu' : M.height ≤ 2 := by
    apply WithBot.coe_le_coe.mp
    simpa using hu
  have hl := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr h)
  apply UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
  apply le_antisymm
  · apply (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
    exact (Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans (by norm_num; exact hu')
  · exact le_trans (by simp) hl

lemma point (J : Ideal B) (hj : J.IsPrime) (hy : Y ∉ J) :
    ∃ v : S → ℂ, v (Sum.inr 0) ≠ 0 ∧ ∀ P ∈ J, eval v P = 0 := by
  by_contra! h
  apply hy
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) J,
    mem_vanishingIdeal_iff]
  intro v hv
  rw [aeval_eq_eval, eval_X]
  by_contra hn
  obtain ⟨P,hP,hne⟩ := h v hn
  exact hne (by simpa only [aeval_eq_eval] using mem_zeroLocus_iff.mp hv P hP)
end ZilberOne


noncomputable section
namespace ZilberOne
open MvPolynomial
def pt (x y : ℂ) : S → ℂ := Sum.elim (fun _ => x) (fun _ => y)
def graph (P : B) (z : ℂ) := eval (pt z (Complex.exp z)) P

lemma growth (P : B) : Differentiable ℂ (graph P) ∧
    ∃ A : ℝ, 0 < A ∧ ∀ z, ‖graph P z‖ ≤ Real.exp (A*(‖z‖+1)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [show graph (C a) = fun _ => a by funext z; simp [graph]]
    refine ⟨differentiable_const _, ‖a‖+1, by positivity, fun z => ?_⟩
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [norm_nonneg a, norm_nonneg z, mul_nonneg (norm_nonneg a) (norm_nonneg z)]
  | add P Q hp hq =>
    obtain ⟨hd,A,ha,hA⟩ := hp
    obtain ⟨he,D,hb,hD⟩ := hq
    have e : graph (P+Q) = fun z => graph P z + graph Q z := by ext; simp [graph]
    rw [e]
    refine ⟨hd.add he, A+D+1, by positivity, fun z => ?_⟩
    let r := ‖z‖+1
    have hr : 1 ≤ r := by simp [r]
    have h1 : ‖graph P z‖ ≤ Real.exp ((A+D)*r) :=
      (hA z).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by linarith : A ≤ A+D) (by linarith : 0 ≤ r)))
    have h2 : ‖graph Q z‖ ≤ Real.exp ((A+D)*r) :=
      (hD z).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by linarith : D ≤ A+D) (by linarith : 0 ≤ r)))
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [← mul_two, add_mul (A+D) 1, one_mul, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp r] : 2 ≤ Real.exp r)
      (Real.exp_pos _).le
  | mul_X P i hp =>
    obtain ⟨hd,A,ha,hA⟩ := hp
    have e : graph (P*X i) = fun z => graph P z * pt z (Complex.exp z) i := by
      funext z; simp [graph]
    rw [e]
    have hi : Differentiable ℂ (fun z => pt z (Complex.exp z) i) := by
      cases i with
      | inl => exact differentiable_id
      | inr => exact Complex.differentiable_exp
    refine ⟨hd.mul hi, A+1, by positivity, fun z => ?_⟩
    rw [norm_mul, add_mul, one_mul, Real.exp_add]
    apply mul_le_mul (hA z) _ (norm_nonneg _) (Real.exp_pos _).le
    cases i with
    | inl =>
      change ‖z‖ ≤ _
      linarith [Real.add_one_le_exp (‖z‖+1)]
    | inr =>
      change ‖Complex.exp z‖ ≤ _
      rw [Complex.norm_exp, Real.exp_le_exp]
      linarith [Complex.re_le_norm z]

lemma slice (P : B) (y : ℂ) :
    ∃ Q : Polynomial ℂ, ∀ x : ℂ, Q.eval x = eval (pt x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a,fun x => by simp⟩
  | add P Q hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    exact ⟨p+q,fun x => by simp [hp,hq]⟩
  | mul_X P i hp =>
    obtain ⟨p,hp⟩ := hp
    cases i with
    | inl => exact ⟨p * Polynomial.X,fun x => by simp [hp,pt]⟩
    | inr => exact ⟨p * Polynomial.C y,fun x => by simp [hp,pt]⟩

lemma fiber (y : ℂ) (hy : y ≠ 0) : {z : ℂ | Complex.exp z = y}.Infinite := by
  let T := 2 * (Real.pi : ℂ) * Complex.I
  have ht : T ≠ 0 := by
    unfold T
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  let f (n : ℤ) := Complex.log y + n * T
  have hinj : Function.Injective f := by
    intro m n e
    exact Int.cast_injective (mul_right_cancel₀ ht (add_left_cancel e))
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n,rfl⟩
  change Complex.exp (f n) = y
  exact (Complex.exp_eq_exp_iff_exists_int.mpr ⟨n,rfl⟩).trans (Complex.exp_log hy)

lemma intersection (P : B) (x y : ℂ) (hy : y ≠ 0) (h : eval (pt x y) P = 0) :
    ∃ z, graph P z = 0 := by
  by_contra! hn
  obtain ⟨hd,A,ha,hA⟩ := growth P
  obtain ⟨Q,hq⟩ := slice P y
  obtain ⟨R,hr⟩ := slice P y⁻¹
  let W := Q * R.comp (-Polynomial.X)
  have he (z : ℂ) : W.eval z = eval (pt z y) P * eval (pt (-z) y⁻¹) P := by
    simp [W, Polynomial.eval_comp,hq,hr]
  have hw : W = Polynomial.C (graph P 0 * graph P 0) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (fiber y hy).mono
    intro z hz
    change Complex.exp z = y at hz
    rw [Set.mem_ofPred, he, Polynomial.eval_C, ← symmetric hd hn ha hA z]
    simp only [graph,Complex.exp_neg,hz]
  have hx := he x
  rw [hw, Polynomial.eval_C, h, zero_mul] at hx
  exact mul_ne_zero (hn 0) (hn 0) hx
end ZilberOne

open ExponentialClosedness ZilberOne MvPolynomial
theorem solution (I : Ideal (PolyRing 1))
    (hI : I.IsPrime) (hprod : (∏ i : Fin 1, MvPolynomial.X (Sum.inr i)) ∉ I)
    (ha : IsAdditivelyFree I) (_hm : IsMultiplicativelyFree I) (_hr : IsRotund I) :
    ∃ z : Fin 1 → ℂ,
      ∀ p ∈ I, MvPolynomial.eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0 := by
  obtain ⟨P,hP⟩ := (principal I hI ha).principal
  change I = Ideal.span {P} at hP
  obtain ⟨v,hy,hv⟩ := point I hI (by simpa [Y] using hprod)
  have he : pt (v (Sum.inl 0)) (v (Sum.inr 0)) = v := by
    funext i
    rcases i with i | i <;> rw [Subsingleton.elim i 0] <;> rfl
  have hp : P ∈ I := by rw [hP]; exact Ideal.subset_span (by simp)
  obtain ⟨z,hz⟩ := intersection P _ _ hy (by rw [he]; exact hv P hp)
  refine ⟨fun _ => z, ?_⟩
  intro Q hQ
  rw [hP, Ideal.mem_span_singleton] at hQ
  obtain ⟨R,rfl⟩ := hQ
  rw [map_mul]
  exact mul_eq_zero_of_left hz _

