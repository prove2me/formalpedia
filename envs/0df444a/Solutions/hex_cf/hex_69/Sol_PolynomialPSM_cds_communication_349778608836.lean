-- Prove2me | solution 1 for PolynomialPSM.cds_communication_349778608836
-- status  : ACCEPTED   (prove)
-- author  : @Kevin Bogner
-- created : 2026-12-12T19:44:00.309418+00:00
-- url     : https://prove2.me/submissions/0d1b4b7f-7fd4-4e6b-9eb5-c14bfa47c0c8

import Definitions.hex_7c.hex_e0.Def_PolynomialPSM_Model
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib

/-!
# Perfect one-bit conditional disclosure with a short message from Alice

For the common campaign model see the final section and the theorem `solution`.
The proof first constructs a protocol for arbitrary rows and an n-bit
column. It charges shared randomness and both messages separately.
The reduction to the campaign restricts the rows to n-bit inputs and
counts only the total number of transmitted bits.

This AI-assisted proof uses the shared-tree and sampling ideas of Dmitry
Grinko, masked degree reduction and conditional correction. Parts of the
counting, coding and hidden selection proofs adapt the earlier formalization
of Kevin Bogner and Philip Verduyn Lunel.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 2048

/- Disclosure.Means -/
section Part

/-!
# Uniform means on finite sets

We use densities relative to uniform measures. The resampling identity
lets us average the randomness for one group of slots before comparing
two output laws.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped BigOperators Classical

variable {I J A B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]

theorem avg_ext {f g : I → ℝ} (h : ∀ i, f i = g i) :
    (𝔼 i, f i) = 𝔼 i, g i :=
  expect_congr rfl fun i _ => h i

theorem avg_le {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    (𝔼 i, f i) ≤ 𝔼 i, g i :=
  expect_le_expect fun i _ => h i

theorem avg_bound [Nonempty I] {c : ℝ} {f : I → ℝ} (h : ∀ i, f i ≤ c) :
    (𝔼 i, f i) ≤ c := by
  simpa only [Fintype.expect_const] using avg_le (g := fun _ => c) h

theorem abs_avg (f : I → ℝ) : |𝔼 i, f i| ≤ 𝔼 i, |f i| := by
  rw [abs_le]
  exact ⟨neg_le.mp (by rw [← expect_neg_distrib]; exact avg_le fun _ => neg_le_abs _),
    avg_le fun _ => le_abs_self _⟩

theorem avg_product (f : I × J → ℝ) :
    (𝔼 a, f a) = 𝔼 i, 𝔼 j, f (i,j) := by
  simpa only [univ_product_univ] using expect_product (univ : Finset I) (univ : Finset J) f

theorem avg_pi {X : I → Type} [∀ i, Fintype (X i)] [DecidableEq I]
    (f : (i : I) → X i → ℝ) :
    (𝔼 x : (i : I) → X i, ∏ i, f i (x i)) = ∏ i, 𝔼 a, f i a := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_pi, Nat.cast_prod,
    prod_div_distrib, Fintype.prod_sum]

theorem avg_coords [DecidableEq I] (f : I → A → ℝ) :
    (𝔼 x : I → A, ∏ i, f i (x i)) = ∏ i, 𝔼 a, f i a :=
  avg_pi (X := fun _ => A) f

theorem resample {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    [DecidableEq I] (j : I) (f : ((i : I) → X i) → ℝ) :
    (𝔼 x : (i : I) → X i, 𝔼 a, f (Function.update x j a)) = 𝔼 x, f x := by
  let e : (((i : I) → X i) × X j) ≃ (((i : I) → X i) × X j) := {
    toFun := fun p => (Function.update p.1 j p.2, p.1 j)
    invFun := fun p => (Function.update p.1 j p.2, p.1 j)
    left_inv := by intro p; simp
    right_inv := by intro p; simp }
  simpa only [avg_product, Fintype.expect_const] using
    Fintype.expect_equiv e (fun p => f (Function.update p.1 j p.2))
      (fun p => f p.1) (fun _ => rfl)

theorem resample_const [DecidableEq I] [Nonempty A] (j : I) (f : (I → A) → ℝ) :
    (𝔼 x : I → A, 𝔼 a, f (Function.update x j a)) = 𝔼 x, f x :=
  resample (X := fun _ => A) j f

theorem avg_shift [AddGroup A] (a : A) (f : A → ℝ) :
    (𝔼 x, f (x + a)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ fun _ => rfl

theorem avg_shift_left [AddGroup A] (a : A) (f : A → ℝ) :
    (𝔼 x, f (a + x)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addLeft a) _ _ fun _ => rfl

/-- A pointwise form of the second moment bound, also valid at a zero
of the reference density. -/
theorem point_chi {u v t : ℝ} (hv : 0 ≤ v) (hz : v = 0 → u = 0) :
    2*t*|u-v| ≤ u^2 / v - 2*u + (1+t^2)*v := by
  rcases hv.eq_or_lt with h|h
  · simp [← h, hz h.symm]
  rw [← sub_le_iff_le_add, le_sub_iff_add_le, le_div_iff₀ h]
  nlinarith [sq_abs (u-v), sq_nonneg (|u-v| - t*v)]

theorem chi_bound [Nonempty I] {u v : I → ℝ} {t : ℝ}
    (ht : 0 < t) (hv : ∀ i, 0 ≤ v i) (hz : ∀ i, v i = 0 → u i = 0)
    (hu1 : (𝔼 i, u i) = 1) (hv1 : (𝔼 i, v i) = 1)
    (h : (𝔼 i, (u i)^2 / v i) ≤ 1 + t^2) :
    (𝔼 i, |u i - v i|) ≤ t := by
  have hh := avg_le (fun i => point_chi (t := t) (hv i) (hz i))
  rw [← mul_expect, expect_add_distrib, expect_sub_distrib, ← mul_expect,
    ← mul_expect, hu1, hv1] at hh
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 2) ht)
  nlinarith

theorem power_small {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (ht' : t ≤ 1) (m : ℕ)
    (h : (m:ℝ) * u ≤ t / 2) : (1 + u)^m ≤ 1 + t := by
  have hh : (1 + u)^m ≤ Real.exp (m * u) := by
    rw [add_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp _) m
  have hmu : 0 ≤ (m : ℝ) * u := by positivity
  have hx : (m : ℝ) * u < 1 := by linarith
  refine hh.trans ((Real.exp_bound_div_one_sub_of_interval hmu hx).trans ?_)
  rw [div_le_iff₀ (by linarith : 0 < 1 - (m:ℝ)*u)]
  nlinarith [mul_le_mul_of_nonneg_right h ht]

end Disclosure

end

end Part

/- Disclosure.Batch -/
section Part

/-!
# Replacing independent samples by a few seeds

Slots in the same batch share a uniform seed. We bound all batches at once.
The second moment compares two independent seed vectors. Each batch incurs
a factor greater than one only if the two seeds for that batch coincide.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

variable {I G U R : Type} [Fintype I] [Fintype G] [Fintype U] [Fintype R]
  [DecidableEq G] [DecidableEq U] [DecidableEq I] [Nonempty U] [Nonempty R]

/-- The expected cost of a seed coincidence. -/
theorem one_bucket (b : ℕ) {l C : ℝ} (hl : 0 ≤ l) (hc : b*l ≤ C) (u : U) :
    (𝔼 v, (if u = v then 1+l else 1)^b) ≤ 1 + Real.exp C / Fintype.card U := by
  calc
    _ ≤ 𝔼 v : U, ((1 : ℝ) + (if u = v then Real.exp C else 0)) := by
      apply avg_le
      intro v
      split
      · have hb : (1+l)^b ≤ Real.exp C := by
          refine le_trans ?_ (Real.exp_le_exp.mpr hc)
          rw [Real.exp_nat_mul, add_comm]
          exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp _) _
        linarith
      · simp
    _ = _ := by
      rw [expect_add_distrib, Fintype.expect_const]
      simp only [Fintype.expect_eq_sum_div_card, sum_ite_eq, mem_univ, ite_true]

omit [DecidableEq I] in
theorem coincidences (bucket : I → G) {l C e : ℝ} (hl : 0 ≤ l)
    (hc : ∀ g, ((univ.filter fun i => bucket i = g).card : ℝ) * l ≤ C)
    (he : 0 ≤ e) (he' : e ≤ 1)
    (hs : (Fintype.card G : ℝ) * (Real.exp C / Fintype.card U) ≤ e/2)
    (u : G → U) :
    (𝔼 v : G → U, ∏ i : I, if u (bucket i) = v (bucket i) then 1+l else 1) ≤ 1 + e := by
  let b (g : G) := (univ.filter fun i : I => bucket i = g).card
  have regroup (v : G → U) :
      (∏ i : I, if u (bucket i) = v (bucket i) then 1+l else 1) =
        ∏ g : G, (if u g = v g then 1+l else 1)^b g := by
    rw [← prod_fiberwise univ bucket]
    refine prod_congr rfl fun g _ => ?_
    unfold b
    rw [← prod_const]
    apply prod_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  simp_rw [regroup]
  rw [avg_coords (fun g v => (if u g = v then 1+l else 1)^b g)]
  refine le_trans ?_ (power_small (by positivity) he he' _ hs)
  rw [← card_univ (α := G), ← prod_const]
  refine prod_le_prod ?_ (fun g _ => one_bucket (b g) hl (hc g) (u g))
  intro g _
  apply expect_nonneg
  intro v _
  split <;> positivity

def compressed (bucket : I → G) (f : R → U → ℝ) (x : I → R) : ℝ :=
  𝔼 u : G → U, ∏ i, f (x i) (u (bucket i))

omit [Nonempty U] [Nonempty R] [DecidableEq U] in
theorem second_moment (bucket : I → G) (f : R → U → ℝ) (b : R → ℝ) :
    (𝔼 x : I → R, compressed bucket f x ^ 2 / ∏ i, b (x i)) =
    𝔼 u : G → U, 𝔼 v : G → U, ∏ i, 𝔼 x : R,
      f x (u (bucket i)) * f x (v (bucket i)) / b x := by
  simp only [compressed, pow_two, Fintype.expect_mul_expect, expect_div,
    ← prod_mul_distrib, ← prod_div_distrib]
  rw [expect_comm]
  apply avg_ext
  intro u
  rw [expect_comm]
  exact avg_ext fun v => avg_coords (fun i x =>
    f x (u (bucket i)) * f x (v (bucket i)) / b x)

theorem batch_compare (bucket : I → G) (f : R → U → ℝ) (b : R → ℝ)
    (hf : ∀ x u, 0 ≤ f x u) (hb : ∀ x, 0 ≤ b x)
    (hsupp : ∀ x, b x = 0 → ∀ u, f x u = 0)
    (hm : ∀ u, (𝔼 x, f x u) = 1) (hm' : (𝔼 x, b x) = 1)
    {l C t : ℝ} (hl : 0 ≤ l)
    (hh : ∀ u v, (𝔼 x, f x u * f x v / b x) ≤ if u = v then 1+l else 1)
    (hc : ∀ g, ((univ.filter fun i => bucket i = g).card : ℝ) * l ≤ C)
    (ht : 0 < t) (ht' : t ≤ 1)
    (hs : (Fintype.card G : ℝ) * (Real.exp C / Fintype.card U) ≤ t^2/2) :
    (𝔼 x : I → R, |compressed bucket f x - ∏ i, b (x i)|) ≤ t := by
  apply chi_bound ht (fun x => prod_nonneg fun _ _ => hb _)
  · intro x hx
    obtain ⟨i,hi,he⟩ := prod_eq_zero_iff.mp hx
    exact expect_eq_zero fun u _ => prod_eq_zero hi (hsupp _ he _)
  · unfold compressed
    rw [expect_comm]
    have h (u : G → U) : (𝔼 x : I → R, ∏ i, f (x i) (u (bucket i))) = 1 := by
      rw [avg_coords (fun i x => f x (u (bucket i)))]
      simp only [hm, prod_const_one]
    simp only [h, Fintype.expect_const]
  · rw [avg_coords (fun _ x => b x)]
    simp only [hm', prod_const_one]
  rw [second_moment]
  refine avg_bound fun u => le_trans ?_
    (coincidences bucket hl hc (sq_nonneg t) (by nlinarith) hs u)
  exact avg_le fun v => prod_le_prod
    (fun _ _ => expect_nonneg fun x _ => div_nonneg (mul_nonneg (hf _ _) (hf _ _)) (hb x))
    (fun _ _ => hh _ _)

end Disclosure

end

end Part

/- Disclosure.Affine -/
section Part

/-!
# Affine ticket generation

At each location the slots in a batch read the same seed. Independent
affine functions in the different slots turn it into local tickets.
Two distinct values of the seed give independent tickets over the random
choice of one affine function.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

abbrev F := ZMod 2
abbrev Bits (k : ℕ) := Fin k → F
abbrev Seed (k : ℕ) := Fin k → Bool
abbrev Gen (k t : ℕ) := Bits t × (Fin k → Bits t)

variable {k t : ℕ}

theorem card_bits (a : ℕ) : Fintype.card (Bits a) = 2^a := by
  simp [Bits, F, ZMod.card]

theorem card_seed (a : ℕ) : Fintype.card (Seed a) = 2^a := by
  simp [Seed]

theorem zcases (z : F) : z = 0 ∨ z = 1 := by revert z; decide

theorem zadd (z : F) : z + z = 0 := by revert z; decide

theorem zsub (z w : F) : z - w = z + w := by revert z w; decide

def ticket (p : Gen k t) (u : Seed k) : Bits t :=
  p.1 + ∑ i, if u i then p.2 i else 0

theorem ticket_add (p p' : Gen k t) (u : Seed k) :
    ticket (p+p') u = ticket p u + ticket p' u := by
  simp only [ticket, Prod.fst_add, Prod.snd_add, Pi.add_apply, ite_add_zero, sum_add_distrib]
  abel

theorem ticket_uniform (u : Seed k) (f : Bits t → ℝ) :
    (𝔼 p : Gen k t, f (ticket p u)) = 𝔼 a, f a := by
  rw [avg_product, expect_comm]
  simp only [ticket, avg_shift, Fintype.expect_const]

theorem ticket_pair_shift (u v : Seed k) (h : u ≠ v) (a b : Bits t) :
    ∃ p : Gen k t, ticket p u = a ∧ ticket p v = b := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ v i := by
    by_contra! h'
    exact h (funext h')
  let p (x y : Bits t) : Gen k t := (x, fun j => if i = j then y-x else 0)
  have he (x y : Bits t) (w : Seed k) :
      ticket (p x y) w = if w i then y else x := by
    unfold ticket
    rw [sum_eq_single i]
    · cases hw : w i <;> simp [p]
    · intro j _ hj
      simp [p, Ne.symm hj]
    · simp
  cases hu : u i <;> cases hv : v i <;> simp_all only [ne_eq, not_true_eq_false, Bool.false_eq_true,
      Bool.true_eq_false, not_false_eq_true]
  · exact ⟨p a b, by simp [he,hu], by simp [he,hv]⟩
  · exact ⟨p b a, by simp [he,hu], by simp [he,hv]⟩

theorem ticket_independent (u v : Seed k) (h : u ≠ v) (f : Bits t → Bits t → ℝ) :
    (𝔼 p : Gen k t, f (ticket p u) (ticket p v)) = 𝔼 a, 𝔼 b, f a b := by
  have shift (a b : Bits t) :
      (𝔼 p : Gen k t, f (ticket p u + a) (ticket p v + b)) =
        𝔼 p : Gen k t, f (ticket p u) (ticket p v) := by
    obtain ⟨r,r1,r2⟩ := ticket_pair_shift u v h a b
    simpa only [ticket_add, r1, r2] using avg_shift r (fun p => f (ticket p u) (ticket p v))
  calc
    _ = 𝔼 a, 𝔼 b, 𝔼 p : Gen k t, f (ticket p u + a) (ticket p v + b) := by
      simp only [shift, Fintype.expect_const]
    _ = 𝔼 a, 𝔼 b, f a b := by
      simp_rw [expect_comm (univ : Finset (Bits t)) (univ : Finset (Gen k t))]
      simp only [avg_shift_left]
      apply (avg_ext (g := fun _ => 𝔼 a, 𝔼 b, f a b) _).trans (Fintype.expect_const _)
      intro p
      exact avg_shift_left (ticket p u) (fun a => 𝔼 b, f a b)

end Disclosure

end

end Part

/- Disclosure.Channel -/
section Part

/-!
# A batch comparison for one local choice

An independent environment z describes the tickets at other locations.
Averaging a local ticket gives the reference distribution. Random affine
functions allow the comparison to use a second moment averaged over z.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

variable {I G Z W A B : Type} [Fintype I] [Fintype G] [Fintype Z] [Fintype W]
  [Fintype A] [Fintype B] [DecidableEq I]

theorem avg_pairs (f : (I → A × B) → ℝ) :
    (𝔼 x, f x) = 𝔼 a : I → A, 𝔼 b : I → B, f (fun i => (a i,b i)) := by
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => A) (fun _ => B)
  rw [← Fintype.expect_equiv e.symm (fun p => f (fun i => (p.1 i,p.2 i))) f (fun _ => rfl)]
  exact avg_product _

/-- A channel with a uniform auxiliary input. -/
structure Channel (Z W : Type) [Fintype Z] [Fintype W] (t : ℕ) (l : ℝ) where
  a : Z → Bits t → W → ℝ
  b : Z → W → ℝ
  nn : ∀ z u w, 0 ≤ a z u w
  norm : ∀ z u, (𝔼 w, a z u w) = 1
  eq : ∀ z w, (𝔼 u, a z u w) = b z w
  variance : (𝔼 z, 𝔼 w, 𝔼 u, (a z u w - b z w)^2 / b z w) ≤ l

namespace Channel
variable {k t : ℕ} {l C ε : ℝ} (p : Channel Z W t l)

theorem b_nn (z : Z) (w : W) : 0 ≤ p.b z w := by
  rw [← p.eq]
  exact expect_nonneg fun _ _ => p.nn _ _ _

theorem b_norm (z : Z) : (𝔼 w, p.b z w) = 1 := by
  simp_rw [← p.eq]
  rw [expect_comm]
  simp only [p.norm, Fintype.expect_const]

theorem vanishes (z : Z) (w : W) (h : p.b z w = 0) (u : Bits t) :
    p.a z u w = 0 := by
  rw [← p.eq] at h
  exact (expect_eq_zero_iff_of_nonneg (fun _ _ => p.nn z _ w)).mp h u (mem_univ _)

theorem moment_identity (z : Z) (w : W) :
    (𝔼 u, p.a z u w * p.a z u w / p.b z w) =
    (𝔼 u, (p.a z u w - p.b z w)^2 / p.b z w) + p.b z w := by
  by_cases h : p.b z w = 0
  · simp [h]
  rw [← expect_div, ← expect_div, div_add' _ _ _ h]
  simp_rw [sub_sq, pow_two, expect_add_distrib, expect_sub_distrib,
    ← expect_mul, ← mul_expect, Fintype.expect_const, p.eq]
  ring

variable [Nonempty Z] [Nonempty W]

omit [Nonempty W] in
theorem cross (u v : Seed k) :
    (𝔼 z : Z, 𝔼 w : W, 𝔼 r : Gen k t,
      p.a z (ticket r u) w * p.a z (ticket r v) w / p.b z w) ≤
      if u = v then 1+l else 1 := by
  split
  next h =>
    subst v
    have unif (z : Z) (w : W) := ticket_uniform u (fun a => p.a z a w * p.a z a w / p.b z w)
    simp_rw [unif]
    simp_rw [p.moment_identity, expect_add_distrib, p.b_norm, Fintype.expect_const]
    linarith [p.variance]
  next h =>
    have hh (z : Z) (w : W) :
        (𝔼 r : Gen k t, p.a z (ticket r u) w * p.a z (ticket r v) w / p.b z w) =
          p.b z w := by
      rw [ticket_independent u v h (fun a b => p.a z a w * p.a z b w / p.b z w)]
      simp_rw [← expect_div, ← Fintype.expect_mul_expect (fun a => p.a z a w)
        (fun b => p.a z b w), p.eq]
      by_cases hz : p.b z w = 0
      · simp [hz]
      · field_simp
    simp only [hh, p.b_norm, Fintype.expect_const, le_refl]

theorem compare [DecidableEq G] (bucket : I → G) (hl : 0 ≤ l)
    (hc : ∀ g, ((univ.filter fun i => bucket i = g).card : ℝ) * l ≤ C)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hs : (Fintype.card G : ℝ) * (Real.exp C / Fintype.card (Seed k)) ≤ ε^2/2) :
    (𝔼 z : I → Z, 𝔼 w : I → W, 𝔼 r : I → Gen k t,
       |(𝔼 u : G → Seed k, ∏ i, p.a (z i) (ticket (r i) (u (bucket i))) (w i)) -
          ∏ i, p.b (z i) (w i)|) ≤ ε := by
  let f (x : Z × W × Gen k t) (u : Seed k) := p.a x.1 (ticket x.2.2 u) x.2.1
  let b (x : Z × W × Gen k t) := p.b x.1 x.2.1
  have fm (u : Seed k) : (𝔼 x, f x u) = 1 := by
    simp only [f, avg_product (I := Z), avg_product (I := W)]
    refine (avg_ext (g := fun _ => 1) ?_).trans (Fintype.expect_const _)
    intro z
    rw [expect_comm]
    simp only [p.norm, Fintype.expect_const]
  have bm : (𝔼 x, b x) = 1 := by
    simp only [avg_product, b, Fintype.expect_const, p.b_norm]
  have mm (u v : Seed k) :
      (𝔼 x, f x u * f x v / b x) ≤ if u = v then 1+l else 1 := by
    simp only [avg_product (I := Z), avg_product (I := W), f, b]
    exact p.cross u v
  have H := batch_compare bucket f b (fun _ _ => p.nn _ _ _) (fun _ => p.b_nn _ _)
    (fun x hx u => p.vanishes x.1 x.2.1 hx _) fm bm hl mm hc he he' hs
  rw [avg_pairs] at H
  simp_rw [avg_pairs (I := I) (A := W) (B := Gen k t)] at H
  exact H

end Channel
end Disclosure

end

end Part

/- Disclosure.Design -/
section Part

/-!
# Random affine designs for all locations

The environment in the channel estimate consists of all the slots'
tickets away from one location. For fixed seeds the random design
produces a uniform array of tickets. We can replace the design at a
single location independently after removing that ticket from the
environment.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

abbrev Design (J I : Type) (k t : ℕ) := J → I → Gen k t

/-- Each slot is assigned to one batch at every location. -/
structure Batches (J I : Type) where
  groups : J → ℕ
  bucket : (j : J) → I → Fin (groups j)

namespace Batches
variable {J I W : Type} {k t : ℕ}

abbrev Seeds (b : Batches J I) (k : ℕ) := (j : J) → Fin (b.groups j) → Seed k

def draw (b : Batches J I) (p : Design J I k t) (u : b.Seeds k) (i : I) (j : J) :
    Bits t := ticket (p j i) (u j (b.bucket j i))

variable [DecidableEq J] [DecidableEq I] [Fintype J] [Fintype I] (b : Batches J I)

theorem draw_uniform (u : b.Seeds k) (f : (I → J → Bits t) → ℝ) :
    (𝔼 p, f (b.draw p u)) = 𝔼 z, f z := by
  have inv (z : I → J → Bits t) :
      (𝔼 p, f (b.draw p u + z)) = 𝔼 p, f (b.draw p u) := by
    let r : Design J I k t := fun j i => (z i j,0)
    have h (p : Design J I k t) : b.draw (p + r) u = b.draw p u + z := by
      funext i j
      simp only [draw, Pi.add_apply, ticket_add]
      simp [r, ticket]
    simpa only [h] using avg_shift r (fun p => f (b.draw p u))
  calc
    _ = 𝔼 z, 𝔼 p, f (b.draw p u + z) := by simp only [inv, Fintype.expect_const]
    _ = _ := by rw [expect_comm]; simp only [avg_shift_left, Fintype.expect_const]

variable [Fintype W]

/-- Joint density when every batch uses a single seed. -/
def joint (a : (J → Bits t) → W → ℝ) (p : Design J I k t) (w : I → W) : ℝ :=
  𝔼 u : b.Seeds k, ∏ i, a (b.draw p u i) (w i)

omit [Fintype J] [Fintype I] [DecidableEq I] in
theorem draw_update (p : Design J I k t) (u : b.Seeds k) (j : J)
    (v : Fin (b.groups j) → Seed k) (i : I) :
    b.draw p (Function.update u j v) i =
      Function.update (b.draw p u i) j (ticket (p j i) (v (b.bucket j i))) := by
  ext j'
  by_cases h : j' = j
  · subst j'; simp [draw]
  · simp [draw, h]

omit [Fintype J] [Fintype I] [DecidableEq I] in
theorem draw_replace (p : Design J I k t) (u : b.Seeds k) (j : J)
    (r : I → Gen k t) (i : I) :
    b.draw (Function.update p j r) u i =
      Function.update (b.draw p u i) j (ticket (r i) (u j (b.bucket j i))) := by
  ext j'
  by_cases h : j' = j
  · subst j'; simp [draw]
  · simp [draw, h]

/-- After averaging the current seed, the discrepancy is a function
of the other tickets and the current design only. -/
def delta (j : J) (a c : (J → Bits t) → W → ℝ)
    (z : I → J → Bits t) (w : I → W) (r : I → Gen k t) : ℝ :=
  (𝔼 v : Fin (b.groups j) → Seed k, ∏ i,
    a (Function.update (z i) j (ticket (r i) (v (b.bucket j i)))) (w i)) -
      ∏ i, c (z i) (w i)

omit [Fintype W] [DecidableEq I] in
theorem joint_sub (j : J) (a c : (J → Bits t) → W → ℝ) (p : Design J I k t) (w : I → W) :
    b.joint a p w - b.joint c p w =
      𝔼 u : b.Seeds k, b.delta j a c (b.draw p u) w (p j) := by
  unfold joint
  rw [← resample (X := fun j => Fin (b.groups j) → Seed k) j
      (fun u => ∏ i, a (b.draw p u i) (w i)), ← expect_sub_distrib]
  simp only [delta, b.draw_update]

omit [Fintype W] [DecidableEq I] [Fintype J] in
theorem delta_update (j : J) (a c : (J → Bits t) → W → ℝ)
    (hc : ∀ z l w, c (Function.update z j l) w = c z w)
    (p : Design J I k t) (w : I → W) (u : b.Seeds k) (r : I → Gen k t) :
    b.delta j a c (b.draw (Function.update p j r) u) w (Function.update p j r j) =
    b.delta j a c (b.draw p u) w r := by
  simp only [delta, b.draw_replace, Function.update_self, Function.update_idem, hc]

omit [Fintype W] in
theorem fresh (j : J) (a c : (J → Bits t) → W → ℝ)
    (hc : ∀ z l w, c (Function.update z j l) w = c z w) (u : b.Seeds k) (w : I → W) :
    (𝔼 p : Design J I k t, |b.delta j a c (b.draw p u) w (p j)|) =
      𝔼 z : I → J → Bits t, 𝔼 r : I → Gen k t, |b.delta j a c z w r| := by
  rw [← resample_const j (fun p : Design J I k t => |b.delta j a c (b.draw p u) w (p j)|)]
  simp_rw [b.delta_update j a c hc]
  exact b.draw_uniform u fun z => 𝔼 r : I → Gen k t, |b.delta j a c z w r|

theorem step [Nonempty W] (j : J) (a c : (J → Bits t) → W → ℝ)
    (hc : ∀ z l w, c (Function.update z j l) w = c z w)
    (e : ℝ)
    (h : (𝔼 z : I → J → Bits t, 𝔼 w, 𝔼 r : I → Gen k t, |b.delta j a c z w r|) ≤ e) :
    (𝔼 p : Design J I k t, 𝔼 w, |b.joint a p w - b.joint c p w|) ≤ e := by
  simp_rw [b.joint_sub j a c]
  refine le_trans (avg_le fun p => avg_le fun w => abs_avg _) ?_
  rw [expect_comm]
  simp_rw [expect_comm (univ : Finset (Design J I k t)) (univ : Finset (b.Seeds k))]
  rw [expect_comm]
  apply avg_bound
  intro u
  simp_rw [b.fresh j a c hc u]
  rw [expect_comm]
  exact h

end Batches
end Disclosure

end

end Part

/- Disclosure.Hybrid -/
section Part

/-!
# The complete comparison

We average the independent choices at the shallower locations first.
At every step the second moment hypothesis is on a single slot. The
bound is uniform over the order used between locations of equal depth.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

variable {J I W : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  [Fintype W] {k t : ℕ}

def mix (f : (J → Bits t) → W → ℝ) (E : Finset J)
    (z : J → Bits t) (w : W) : ℝ :=
  𝔼 b : J → Bits t, f (fun i => if i ∈ E then b i else z i) w

omit [Fintype W] in
theorem mix_stable (f : (J → Bits t) → W → ℝ) (E : Finset J) (j : J)
    (z : J → Bits t) (l : Bits t) (w : W) :
    mix f (insert j E) (Function.update z j l) w = mix f (insert j E) z w := by
  apply avg_ext
  intro b
  congr 2
  funext i
  by_cases h : i = j <;> simp [h]

omit [Fintype W] in
theorem mix_insert (f : (J → Bits t) → W → ℝ) (E : Finset J) (j : J)
    (hj : j ∉ E) (z : J → Bits t) (w : W) :
    (𝔼 l, mix f E (Function.update z j l) w) = mix f (insert j E) z w := by
  unfold mix
  rw [expect_comm, ← resample_const j (fun b : J → Bits t =>
    f (fun i => if i ∈ insert j E then b i else z i) w)]
  refine avg_ext fun b => avg_ext fun l => ?_
  congr 2
  funext i
  by_cases h : i = j <;> simp [h, hj]

def oneStep (f : (J → Bits t) → W → ℝ) (E : Finset J) (j : J) : ℝ :=
  𝔼 z, 𝔼 w, (mix f E z w - mix f (insert j E) z w)^2 / mix f (insert j E) z w

def localChannel (f : (J → Bits t) → W → ℝ)
    (hn : ∀ z w, 0 ≤ f z w) (hm : ∀ z, (𝔼 w, f z w) = 1)
    (E : Finset J) (j : J) (hj : j ∉ E) {l : ℝ} (h : oneStep f E j ≤ l) :
    Channel (J → Bits t) W t l where
  a z a := mix f E (Function.update z j a)
  b := mix f (insert j E)
  nn := fun _ _ _ => expect_nonneg fun _ _ => hn _ _
  norm := by
    intro z a
    unfold mix
    rw [expect_comm]
    simp only [hm, Fintype.expect_const]
  eq := mix_insert f E j hj
  variance := by
    unfold oneStep at h
    rw [← resample_const j (fun z : J → Bits t =>
      𝔼 w, (mix f E z w - mix f (insert j E) z w)^2 / mix f (insert j E) z w)] at h
    simp_rw [mix_stable, expect_comm (univ : Finset (Bits t)) (univ : Finset W)] at h
    exact h

theorem telescope (height : J → ℕ) {g : Finset J → ℝ} {e : ℝ}
    (empty : g ∅ = 0)
    (step : ∀ E j, j ∉ E → (∀ i, height i < height j → i ∈ E) →
      g (insert j E) ≤ g E + e) :
    g univ ≤ Fintype.card J * e := by
  have all (E : Finset J) (hE : ∀ j ∈ E, ∀ i, height i < height j → i ∈ E) :
      g E ≤ E.card * e := by
    induction E using Finset.strongInductionOn with
    | _ E ih =>
      rcases E.eq_empty_or_nonempty with h|h
      · simp [h, empty]
      obtain ⟨j,hj,hmax⟩ := E.exists_max_image height h
      have h' (l) (hl : l ∈ E) (i) (hi : height i < height l) : i ∈ E.erase j :=
        mem_erase.mpr ⟨fun he => (not_lt.mpr (hmax l hl)) (he ▸ hi), hE l hl i hi⟩
      have lo := ih (E.erase j) (erase_ssubset hj)
        (fun l hl => h' l (mem_of_mem_erase hl))
      have up := step (E.erase j) j (notMem_erase j E) (h' j hj)
      rw [insert_erase hj] at up
      have hcard : (E.card : ℝ) = (E.erase j).card + 1 := by
        exact_mod_cast (card_erase_add_one hj).symm
      rw [hcard, add_mul, one_mul]
      exact up.trans (add_le_add_left lo _)
  simpa only [card_univ] using all univ fun _ _ i _ => mem_univ i

/-- Average L1 error over designs. The comparison applies to arbitrary
finite output alphabets. -/
theorem hybrid [Nonempty W] (b : Batches J I) (height : J → ℕ)
    (f : (J → Bits t) → W → ℝ)
    (hn : ∀ z w, 0 ≤ f z w) (hm : ∀ z, (𝔼 w, f z w) = 1)
    (l : J → ℝ) (hl : ∀ j, 0 ≤ l j)
    (hv : ∀ E j, j ∉ E → (∀ i, height i < height j → i ∈ E) → oneStep f E j ≤ l j)
    {C ε : ℝ} (hc : ∀ j g, ((univ.filter fun i => b.bucket j i = g).card : ℝ) * l j ≤ C)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hs : ∀ j, (b.groups j : ℝ) * (Real.exp C / Fintype.card (Seed k)) ≤ ε^2/2) :
    (𝔼 p : Design J I k t, 𝔼 w,
      |b.joint f p w - ∏ i : I, 𝔼 z, f z (w i)|) ≤ Fintype.card J * ε := by
  let g (E : Finset J) := 𝔼 p : Design J I k t, 𝔼 w,
      |b.joint f p w - b.joint (mix f E) p w|
  have empty : g ∅ = 0 := by
    have h : mix f ∅ = f := by funext z w; simp [mix]
    simp [g, h]
  have step (E : Finset J) (j : J) (hj : j ∉ E)
      (hsml : ∀ i, height i < height j → i ∈ E) :
      g (insert j E) ≤ g E + ε := by
    let h := localChannel f hn hm E j hj (hv E j hj hsml)
    have hsj : (Fintype.card (Fin (b.groups j)) : ℝ) *
        (Real.exp C / Fintype.card (Seed k)) ≤ ε^2/2 := by simpa using hs j
    have step' := b.step j (mix f E) (mix f (insert j E)) (mix_stable f E j)
      ε (h.compare (b.bucket j) (hl j) (hc j) he he' hsj)
    refine le_trans ?_ (add_le_add_right step' (g E))
    unfold g
    simp_rw [← expect_add_distrib]
    exact avg_le fun _ => avg_le fun _ => abs_sub_le _ _ _
  have full (p : Design J I k t) (w : I → W) :
      b.joint (mix f univ) p w = ∏ i : I, 𝔼 z, f z (w i) := by
    simp [Batches.joint, mix]
  have all := telescope height empty step
  unfold g at all
  simp_rw [full] at all
  exact all

end Disclosure

end

end Part

/- Tree.Defs -/
section Part

/-! # Words, group locations and local decisions for the five-way tree -/

noncomputable section

open Finset
open scoped BigOperators

namespace Tree

abbrev Bit := ZMod 2
abbrev Branch := Fin 5
abbrev Segment := Fin 10 → Bit
abbrev Leaf := Fin 31 → Bit
abbrev Ticket := Fin 26 → Bit
abbrev Choice := Branch → Option (Fin 10)

/-- A local ticket gives either the five decisions in an internal group
or the stop in a final chain. The code need only access these two functions. -/
structure Plan where
  branch : Ticket → Choice
  leaf : Ticket → Fin 32

/-- Only the nonterminal bits are free. The incoming parity determines
the last bit of a final chain. -/
noncomputable def Word : ℕ → Type
  | 0 => Leaf
  | d + 1 => Branch → Segment × Word d

/-- Group locations in the suffix, with the root at depth zero. -/
noncomputable def Node : ℕ → Type
  | 0 => Unit
  | d + 1 => Option (Branch × Node d)

noncomputable instance instWordFintype : ∀ d : ℕ, Fintype (Word d)
  | 0 => inferInstanceAs (Fintype Leaf)
  | d + 1 =>
    letI := instWordFintype d
    inferInstanceAs (Fintype (Branch → Segment × Word d))

noncomputable instance instWordDecidableEq : ∀ d : ℕ, DecidableEq (Word d)
  | 0 => inferInstanceAs (DecidableEq Leaf)
  | d + 1 =>
    letI := instWordDecidableEq d
    inferInstanceAs (DecidableEq (Branch → Segment × Word d))

noncomputable instance instWordGroup : ∀ d : ℕ, AddCommGroup (Word d)
  | 0 => inferInstanceAs (AddCommGroup Leaf)
  | d + 1 =>
    letI := instWordGroup d
    inferInstanceAs (AddCommGroup (Branch → Segment × Word d))

instance instWordInhabited (d : ℕ) : Inhabited (Word d) := ⟨0⟩

noncomputable instance instNodeFintype : ∀ d : ℕ, Fintype (Node d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d + 1 =>
    letI := instNodeFintype d
    inferInstanceAs (Fintype (Option (Branch × Node d)))

noncomputable instance instNodeDecidableEq : ∀ d : ℕ, DecidableEq (Node d)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | d + 1 =>
    letI := instNodeDecidableEq d
    inferInstanceAs (DecidableEq (Option (Branch × Node d)))

def root : ∀ d : ℕ, Node d
  | 0 => ()
  | _ + 1 => none

instance instNodeInhabited (d : ℕ) : Inhabited (Node d) := ⟨root d⟩

/-- Add one common prefix bit. -/
abbrev Full (d : ℕ) := Bit × Word d

abbrev Draw (d : ℕ) := Node d → Ticket

def child {d : ℕ} (D : Draw (d + 1)) (i : Branch) : Draw d :=
  fun u => D (some (i, u))

noncomputable def depth : {d : ℕ} → Node d → ℕ
  | 0, _ => 0
  | _ + 1, none => 0
  | _ + 1, some (_, u) => depth u + 1

/-- The terminal value is fixed by the path parity. -/
def leafBit (θ : Bit) (w : Leaf) : Fin 32 → Bit :=
  Fin.lastCases (θ - ∑ i, w i) w

/-- A zero path on a suffix with zero incoming parity. -/
noncomputable def suffixHit : {d : ℕ} → Word d → Prop
  | 0, w => w = 0
  | d + 1, w => ∃ i : Branch, (w i).1 = 0 ∧ suffixHit (d := d) (w i).2

def hit {d : ℕ} (w : Full d) : Prop := w.1 = 0 ∧ suffixHit w.2

/-- Density of a stop at a specified bit. -/
def stop (b : Bit) : ℝ := if b = 1 then 2 else 0

def through (c : Choice) : Finset Branch := univ.filter fun i => c i = none

/-- Target probability of the specified subset, before selecting stops. -/
def q : ℕ → ℝ
  | 0 => 930749736 / 1000000000
  | 1 => 12330000 / 1000000000
  | 2 => 741000 / 1000000000
  | 3 => 18750 / 1000000000
  | 4 => 550 / 1000000000
  | _ => 14 / 1000000000

def tickets : ℕ → ℕ
  | 0 => 27900000
  | 1 => 3320000
  | 2 => 1795000
  | 3 => 409300
  | 4 => 108200
  | _ => 24864

def ratio (k : ℕ) : ℝ := q k / ((tickets k : ℝ) / 2 ^ 26)
def β : ℝ := 19 / 25
def τ : ℝ := 1 / 32

/-- On each path require its first stop to have a mismatch. -/
noncomputable def suffix (P : Plan) : {d : ℕ} → Bit → Draw d → Word d → ℝ
  | 0, θ, D, w => stop (leafBit θ w (P.leaf (D ())))
  | d + 1, θ, D, w =>
    ∏ i : Branch, match P.branch (D none) i with
      | none => suffix P (d := d) (θ - ∑ j, (w i).1 j) (child D i) (w i).2
      | some j => stop ((w i).1 j)

/-- Number of coordinates constrained by the first stops. -/
noncomputable def count (P : Plan) : {d : ℕ} → Draw d → ℕ
  | 0, _ => 1
  | d + 1, D =>
    let J := through (P.branch (D none))
    (5 - J.card) + ∑ i ∈ J, count P (d := d) (child D i)

/-- Likelihood ratio of target and proposal cuts. -/
noncomputable def weight (P : Plan) : {d : ℕ} → Draw d → ℝ
  | 0, _ => 1
  | d + 1, D =>
    let J := through (P.branch (D none))
    ratio J.card * ∏ i ∈ J, weight P (d := d) (child D i)

/-- Sum of inverse depth discounts over visited groups. -/
noncomputable def charge (P : Plan) : {d : ℕ} → Draw d → ℝ
  | 0, _ => 1
  | d + 1, D =>
    1 + (∑ i ∈ through (P.branch (D none)), charge P (d := d) (child D i)) / β

/-- Probability of skipping the common prefix and using the suffix cut. -/
def skipProb (P : Plan) {d : ℕ} (D : Draw d) : ℝ :=
  τ * weight P D / charge P D

/-- Density against the uniform free mismatches, conditional on all local
tickets and averaged over the additional prefix decision. -/
def density (P : Plan) {d : ℕ} (θ : Bit) (D : Draw d) (w : Full d) : ℝ :=
  (1 - skipProb P D) * stop w.1 + skipProb P D * suffix P (θ - w.1) D w.2

def partialAvg (P : Plan) {d : ℕ} (θ : Bit) (E : Finset (Node d))
    (D : Draw d) (w : Full d) : ℝ :=
  𝔼 b : Draw d, density P θ (fun i => if i ∈ E then b i else D i) w

/-- The probability properties needed by the protocol and by its
comparison with independent decisions. -/
structure Bounds (P : Plan) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  skipProb_range : ∀ {d : ℕ} (D : Draw d), skipProb P D ∈ Set.Icc (0 : ℝ) 1
  thin : ∀ {d : ℕ} (D : Draw d), skipProb P D ^ 2 * 2 ^ count P D ≤ 1
  suffix_nonneg : ∀ {d : ℕ} (θ : Bit) (D : Draw d) (w : Word d), 0 ≤ suffix P θ D w
  suffix_mem : ∀ {d : ℕ} (θ : Bit) (D : Draw d) (w : Word d),
    suffix P θ D w = 0 ∨ suffix P θ D w = 2 ^ count P D
  suffix_avg : ∀ {d : ℕ} (θ : Bit) (D : Draw d), (𝔼 w, suffix P θ D w) = 1
  nonneg : ∀ {d : ℕ} (θ : Bit) (D : Draw d) (w : Full d), 0 ≤ density P θ D w
  avg : ∀ {d : ℕ} (θ : Bit) (D : Draw d), (𝔼 w, density P θ D w) = 1
  no_hit : ∀ {d : ℕ} (D : Draw d) (w : Full d), hit w → density P 0 D w = 0
  hit_prob : ∀ d : ℕ, (5 / 1024 : ℝ) ^ d / C ≤
    𝔼 w : Full d, @ite ℝ (hit w) (Classical.propDecidable _) 1 0
  pos : ∀ {d : ℕ} (w : Full d), 0 < 𝔼 D, density P 1 D w
  inverse : ∀ d : ℕ, (𝔼 w : Full d, (𝔼 D, density P 1 D w)⁻¹) ≤ C
  variance : ∀ {d : ℕ} (θ : Bit) (i : Node d) (E : Finset (Node d)),
    i ∉ E → (∀ j : Node d, depth j < depth i → j ∈ E) →
    (𝔼 D : Draw d, 𝔼 w : Full d,
      (partialAvg P θ E D w - partialAvg P θ (insert i E) D w) ^ 2 /
        partialAvg P θ (insert i E) D w) ≤ C / 5120 ^ depth i

end Tree

end

end Part

/- Disclosure.Pulses -/
section Part

/-!
# Independent pulses

At secret one each slot independently becomes a pulse with probability r.
At secret zero every slot is a background. On a false input the second
moment grows quadratically with r. On a true input the probability of
hitting an all-zero path grows linearly with r.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

variable {I W J : Type} [Fintype W] [Nonempty W] [Fintype I] [DecidableEq I]
  {t d : ℕ} {r C : ℝ} {P : Tree.Plan}

def blend (r x : ℝ) : ℝ := r + (1-r)*x

@[simp] theorem blend_zero (x : ℝ) : blend 0 x = x := by simp [blend]
@[simp] theorem blend_one (r : ℝ) : blend r 1 = 1 := by simp [blend]

theorem blend_nn (hr : r ∈ Set.Icc (0:ℝ) 1) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ blend r x := add_nonneg hr.1 (mul_nonneg (sub_nonneg.mpr hr.2) hx)

theorem blend_avg (r : ℝ) (f : W → ℝ) :
    (𝔼 w, blend r (f w)) = blend r (𝔼 w, f w) := by
  simp only [blend, expect_add_distrib, Fintype.expect_const, ← mul_expect]

theorem blend_identity (r : ℝ) {a : ℝ} (ha : 0 < a) :
    blend r a ^ 2 / a = a + 2*r*(1-a) + r^2*(a⁻¹ + a - 2) := by
  unfold blend
  field_simp
  ring

theorem independent_private (f : W → ℝ) (hf : ∀ w, 0 < f w)
    (hm : (𝔼 w, f w) = 1) (hi : (𝔼 w, (f w)⁻¹) ≤ C)
    (hC : 0 ≤ C) (hr : (Fintype.card I : ℝ) * (r^2 * C) ≤ (1/5000:ℝ)^2/2) :
    (𝔼 w : I → W, |(∏ i, blend r (f (w i))) - ∏ i, f (w i)|) ≤ 1/5000 := by
  have step : (𝔼 w, blend r (f w) ^ 2 / f w) ≤ 1 + r^2 * C := by
    simp_rw [fun w => blend_identity r (hf w)]
    simp only [expect_add_distrib, ← mul_expect, expect_sub_distrib,
      Fintype.expect_const, hm]
    nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg r)]
  apply chi_bound (by norm_num) (fun w => prod_nonneg fun _ _ => (hf _).le)
  · intro w hw
    exact ((prod_pos (fun i (_ : i ∈ (univ : Finset I)) => hf (w i))).ne' hw).elim
  · rw [avg_coords (fun (_ : I) w => blend r (f w))]
    simp only [blend_avg, hm, blend_one, prod_const_one]
  · rw [avg_coords (fun (_ : I) w => f w)]
    simp only [hm, prod_const_one]
  simp only [← prod_pow, ← prod_div_distrib]
  rw [avg_coords (fun (_ : I) w => blend r (f w)^2 / f w), prod_const, card_univ]
  exact (pow_le_pow_left₀ (expect_nonneg fun w _ => div_nonneg (sq_nonneg _) (hf w).le)
    step _).trans (power_small (by positivity) (by norm_num) (by norm_num) _ hr)

theorem variance_blend {a b : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hb : 0 ≤ b) (hz : b = 0 → a = 0) :
    (blend r a - blend r b)^2 / blend r b ≤ (a-b)^2 / b := by
  rcases hb.eq_or_lt with h|h
  · simp [← h, hz h.symm]
  have hpos : 0 < blend r b := by
    have := hr.1
    have := sub_nonneg.mpr hr.2
    rcases hr.1.eq_or_lt with rfl|h'
    · simpa using h
    · unfold blend; positivity
  have hle : (1-r)^2*b ≤ blend r b := by
    unfold blend
    nlinarith [hr.1, mul_nonneg (mul_nonneg hr.1 (sub_nonneg.mpr hr.2)) h.le]
  rw [div_le_div_iff₀ hpos h]
  calc
    _ = (a-b)^2 * ((1-r)^2 * b) := by unfold blend; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (sq_nonneg _)

omit [Nonempty W] in
theorem oneStep_blend [Fintype J] [DecidableEq J] (hr : r ∈ Set.Icc (0:ℝ) 1)
    (f : (J → Bits t) → W → ℝ) (hn : ∀ z w, 0 ≤ f z w)
    (E : Finset J) (j : J) (hj : j ∉ E) :
    oneStep (fun z w => blend r (f z w)) E j ≤ oneStep f E j := by
  have h (S : Finset J) (z : J → Bits t) (w : W) :
      mix (fun z w => blend r (f z w)) S z w = blend r (mix f S z w) :=
    blend_avg r _
  unfold oneStep
  simp_rw [h]
  refine avg_le fun z => avg_le fun w => variance_blend hr
    (expect_nonneg fun _ _ => hn _ _) ?_
  intro hc
  rw [← mix_insert f E j hj] at hc
  have ha (l : Bits t) (_ : l ∈ univ) : 0 ≤ mix f E (Function.update z j l) w :=
    expect_nonneg fun _ _ => hn _ _
  simpa only [Function.update_eq_self] using
    (expect_eq_zero_iff_of_nonneg ha).mp hc (z j) (mem_univ _)

def alarm (w : I → Tree.Full d) : F := if ∃ i, Tree.hit (w i) then 1 else 0

def pulseRate (r : ℝ) (s : F) : ℝ := if s = 0 then 0 else r

def signal (P : Tree.Plan) (r : ℝ) (θ : F) (z : Tree.Draw d) (w : Tree.Full d) : ℝ :=
  blend r (Tree.density P θ z w)

theorem signal_mean (hp : Tree.Bounds P C) (r : ℝ) (θ : F) (z : Tree.Draw d) :
    (𝔼 w, signal P r θ z w) = 1 := by
  unfold signal
  rw [blend_avg, hp.avg, blend_one]

theorem miss_bound (h : 0 ≤ r) (ht : r ≤ 1) (n : ℕ)
    (hn : 1000 ≤ n*r) : (1-r)^n ≤ 1/1000 := by
  have v := one_add_mul_le_pow (le_trans (by norm_num : (-2:ℝ) ≤ 0) h) n
  have le : 1000 * (1-r)^n ≤ 1 := by
    calc
      _ ≤ (1+r)^n * (1-r)^n := mul_le_mul_of_nonneg_right (by linarith)
        (pow_nonneg (sub_nonneg.mpr ht) _)
      _ = ((1+r)*(1-r))^n := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr ht)) (by nlinarith)
  linarith

omit [DecidableEq I] in
theorem error_product (w : I → Tree.Full d) (p : I → ℝ) :
    (∏ i, p i) * (if alarm w = 1 then 0 else 1) =
      ∏ i, (p i * if Tree.hit (w i) then 0 else 1) := by
  by_cases hh : ∃ i, Tree.hit (w i)
  · rw [show alarm w = 1 from if_pos hh, if_pos rfl, mul_zero]
    obtain ⟨i,hi⟩ := hh
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm
  · simp [alarm, show ∀ i, ¬ Tree.hit (w i) by simpa using hh]

theorem correct (hp : Tree.Bounds P C) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hs : 1000 ≤ (Fintype.card I : ℝ) * r * ((5/1024 : ℝ)^d / C))
    (z : I → Tree.Draw d) (s : F) :
    (𝔼 w : I → Tree.Full d, (∏ i, signal P (pulseRate r s) 0 (z i) (w i)) *
      (if alarm w = s then 0 else 1)) ≤ 1/1000 := by
  rcases zcases s with rfl|rfl
  · have zero (w : I → Tree.Full d) :
        (∏ i, signal P (pulseRate r 0) 0 (z i) (w i)) *
          (if alarm w = 0 then 0 else 1) = 0 := by
      by_cases hh : ∃ i, Tree.hit (w i)
      · obtain ⟨i,hi⟩ := hh
        rw [prod_eq_zero (mem_univ i) (by simp [signal,pulseRate,hp.no_hit (z i) _ hi]), zero_mul]
      · simp [alarm,hh]
    simp only [zero, Fintype.expect_const]; norm_num
  let a := 𝔼 w : Tree.Full d, if Tree.hit w then (1:ℝ) else 0
  have h0 : 0 ≤ a := expect_nonneg fun _ _ => by split <;> norm_num
  have h1 : a ≤ 1 := avg_bound fun _ => by split <;> norm_num
  have miss (i : I) :
      (𝔼 w, signal P r 0 (z i) w * (if Tree.hit w then 0 else 1)) = 1 - r*a := by
    have eq (w : Tree.Full d) :
        signal P r 0 (z i) w * (if Tree.hit w then 0 else 1) =
          signal P r 0 (z i) w - r * (if Tree.hit w then 1 else 0) := by
      split
      · next h => simp [signal,blend,hp.no_hit (z i) w h]
      · simp
    simp_rw [eq]
    rw [expect_sub_distrib, ← mul_expect, signal_mean hp]
  simp only [pulseRate, one_ne_zero, ↓reduceIte]
  simp_rw [error_product]
  rw [avg_coords (fun i w => signal P r 0 (z i) w * (if Tree.hit w then 0 else 1))]
  simp only [miss, prod_const, card_univ]
  apply miss_bound (mul_nonneg hr.1 h0) (by nlinarith [mul_le_mul_of_nonneg_right hr.2 h0]) _
  rw [← mul_assoc]
  exact hs.trans (mul_le_mul_of_nonneg_left (hp.hit_prob d)
    (mul_nonneg (by positivity) hr.1))

end Disclosure

end

end Part

/- Bridge.Model -/
section Part

/-!
# Abstract distributions for the staged construction

A uniform ticket at each location describes a cut on all suffix paths.
The extra prefix choice is sampled conditionally on the entire cut.
Only the false inputs (parity one) need a bound on the averaged densities.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

abbrev Draw (J : Type) (t : ℕ) := J → Bits t
abbrev Full (W : Type) := F × W

structure Model (J W : Type) (t : ℕ) where
  skip : Draw J t → ℝ
  suffix : F → Draw J t → W → ℝ
  count : Draw J t → ℕ
  hit : Full W → Prop

variable {J W : Type} {t : ℕ}

def Model.density (P : Model J W t) (θ : F) (D : Draw J t) (w : Full W) : ℝ :=
  (1 - P.skip D) * Tree.stop w.1 + P.skip D * P.suffix (θ - w.1) D w.2

structure Bounds [Fintype W] (P : Model J W t) (C η : ℝ) : Prop where
  one_le : 1 ≤ C
  skip_range : ∀ D, P.skip D ∈ Set.Icc (0 : ℝ) 1
  thin : ∀ D, P.skip D * (P.count D : ℝ) ≤ C
  suffix_nonneg : ∀ θ D w, 0 ≤ P.suffix θ D w
  suffix_bound : ∀ θ D w, P.suffix θ D w ≤ 2 ^ P.count D
  suffix_avg : ∀ θ D, (𝔼 w, P.suffix θ D w) = 1
  no_hit : ∀ D w, P.hit w → P.density 0 D w = 0
  hit_prob : η ≤ 𝔼 w, if P.hit w then (1:ℝ) else 0

/-- At each hybrid step, average all the earlier locations and one more. -/
def influence [Fintype J] [DecidableEq J] [Fintype W] (p : ℝ)
    (f : Draw J t → W → ℝ) (E : Finset J) (j : J) : ℝ :=
  𝔼 z, 𝔼 w, |mix f E z w - mix f (insert j E) z w| ^ p /
    (mix f (insert j E) z w) ^ (p - 1)

structure Privacy [Fintype J] [DecidableEq J] [Fintype W]
    (P : Model J W t) (C p r : ℝ) (height : J → ℕ) (l : J → ℝ) : Prop where
  power : p ∈ Set.Ioc (1:ℝ) 2
  rate : r ∈ Set.Ioc (0:ℝ) (1/2)
  inverse : (𝔼 w, ((𝔼 z, P.density 1 z w) + r)⁻¹) ≤ C
  nonneg : ∀ j, 0 ≤ l j
  step : ∀ E j, j ∉ E → (∀ i, height i < height j → i ∈ E) →
    influence p (P.density 1) E j ≤ l j

/-- An edge has a location and a port within it. Port numbers may be
reused on different paths. The index zero is reserved for the prefix. -/
structure Layout (J W : Type) (t m B : ℕ) where
  Path : Type
  edge : Path → Fin m → J × Fin B
  stage : J → Fin B → ℕ
  mark : J → Fin B → Bits t → Prop
  make : (Path → Fin m → F) → W
  aligned : ∀ a i, stage (edge a i).1 (edge a i).2 = i.val + 1

variable {m B : ℕ}

def Layout.Consistent (L : Layout J W t m B) (v : L.Path → Fin m → F) : Prop :=
  ∀ a b i, (∀ j ≤ i, L.edge a j = L.edge b j) → v a i = v b i

def Layout.marked (L : Layout J W t m B) (D : Draw J t) (a : L.Path) (i : Fin m) :=
  L.mark (L.edge a i).1 (L.edge a i).2 (D (L.edge a i).1)

/-- For each path the residual parity is the sum of its answer bits,
up to the common offset from the prefix. Agreement at the first marked
edge of every path suffices to evaluate the fixed density. -/
def Layout.Local [Add W] (L : Layout J W t m B) (P : Model J W t) : Prop :=
  ∀ (D : Draw J t) (v v' : L.Path → Fin m → F) (θ θ' : F),
    L.Consistent v → L.Consistent v' →
    (∀ a, ∑ i, v a i = θ) → (∀ a, ∑ i, v' a i = θ') →
    (∀ a i, L.marked D a i → (∀ j < i, ¬L.marked D a j) → v a i = v' a i) →
    ∀ (δ : F) (z : W),
      P.suffix (θ - δ) D (z + L.make v) = P.suffix (θ' - δ) D (z + L.make v')

end Bridge

end

end Part

/- Tree.Average -/
section Part

/-! # Finite product averages -/

noncomputable section

open Finset
open scoped BigOperators

namespace Tree

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]

lemma avg_congr {f g : A → ℝ} (h : ∀ a, f a = g a) : (𝔼 a, f a) = 𝔼 a, g a :=
  expect_congr rfl fun a _ => h a

lemma avg_le {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : (𝔼 a, f a) ≤ 𝔼 a, g a :=
  expect_le_expect fun a _ => h a

lemma avg_nonneg {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ 𝔼 a, f a :=
  expect_nonneg fun a _ => h a

lemma avg_prod (f : A × B → ℝ) :
    (𝔼 p, f p) = 𝔼 a, 𝔼 b, f (a, b) := by
  simpa only [univ_product_univ] using expect_product univ univ f

lemma avg_mul (f : A → ℝ) (g : B → ℝ) :
    (𝔼 p : A × B, f p.1 * g p.2) = (𝔼 a, f a) * 𝔼 b, g b := by
  rw [avg_prod, Fintype.expect_mul_expect]

lemma avg_pi (f : I → A → ℝ) :
    (𝔼 v : I → A, ∏ i, f i (v i)) = ∏ i, 𝔼 a, f i a := by
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, Fintype.prod_sum,
    Fintype.card_pi, Nat.cast_prod]

lemma avg_pi_on [Nonempty A] (s : Finset I) (f : I → A → ℝ) :
    (𝔼 v : I → A, ∏ i ∈ s, f i (v i)) = ∏ i ∈ s, 𝔼 a, f i a := by
  have h := avg_pi (fun i a => if i ∈ s then f i a else 1)
  have he (i : I) : (𝔼 a, if i ∈ s then f i a else 1) =
      if i ∈ s then 𝔼 a, f i a else 1 := by
    by_cases hi : i ∈ s <;> simp [hi]
  simpa only [he, prod_ite_mem, univ_inter] using h

lemma avg_coord [Nonempty A] (i : I) (f : A → ℝ) :
    (𝔼 v : I → A, f (v i)) = 𝔼 a, f a := by
  simpa using avg_pi_on (A := A) {i} (fun _ => f)

lemma avg_restrict [Nonempty A] (p : I → Prop) [DecidablePred p]
    (f : ({i // p i} → A) → ℝ) :
    (𝔼 v : I → A, f (fun i => v i)) = 𝔼 u, f u := by
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => A)
  have h := Fintype.expect_equiv e (fun v => f (fun i => v i)) (fun v => f v.1)
    (fun _ => rfl)
  simpa only [avg_prod, Fintype.expect_const] using h

lemma avg_twist_pi (f : I → A → B → ℝ) :
    (𝔼 v : I → A, 𝔼 w : I → B, ∏ i, f i (v i) (w i)) =
      ∏ i, 𝔼 a, 𝔼 b, f i a b := by
  simp_rw [avg_pi (A := B)]
  exact avg_pi (fun i a => 𝔼 b, f i a b)

lemma avg_sq (f : A → ℝ) [Nonempty A] :
    (𝔼 a, f a) ^ 2 ≤ 𝔼 a, f a ^ 2 := by
  simpa [Fintype.expect_const] using
    expect_mul_sq_le_sq_mul_sq univ f (fun _ => (1 : ℝ))

lemma avg_div_const (f : A → ℝ) (c : ℝ) :
    (𝔼 a, f a / c) = (𝔼 a, f a) / c := by
  simp only [div_eq_mul_inv, expect_mul]

lemma avg_sq_div [Nonempty A] (f g : A → ℝ) (hg : ∀ a, 0 ≤ g a)
    (hf : ∀ a, g a = 0 → f a = 0) :
    (𝔼 a, f a) ^ 2 / (𝔼 a, g a) ≤ 𝔼 a, f a ^ 2 / g a := by
  have hpos := avg_nonneg hg
  rcases hpos.eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    exact avg_nonneg fun a => div_nonneg (sq_nonneg _) (hg a)
  let t := (𝔼 a, f a) / (𝔼 a, g a)
  have haux : (𝔼 a, (2 * t * f a - t ^ 2 * g a)) ≤ 𝔼 a, f a ^ 2 / g a := by
    refine avg_le fun a => ?_
    rcases (hg a).eq_or_lt with h | h
    · simp [← h, hf a h.symm]
    rw [le_div_iff₀ h]
    nlinarith [sq_nonneg (f a - t * g a)]
  rw [expect_sub_distrib, ← mul_expect, ← mul_expect] at haux
  convert haux using 1
  dsimp [t]
  field_simp
  ring

lemma avg_eq_zero {f : A → ℝ} (h : ∀ a, 0 ≤ f a) (hz : 𝔼 a, f a = 0) (a : A) :
    f a = 0 :=
  (expect_eq_zero_iff_of_nonneg (s := univ) (fun i _ => h i)).mp hz a (mem_univ _)

lemma avg_entry_le [Nonempty A] {f : A → ℝ} (hf : ∀ a, 0 ≤ f a) (a : A) :
    f a ≤ (Fintype.card A : ℝ) * 𝔼 x, f x := by
  rw [Fintype.card_mul_expect]
  exact single_le_sum (fun x _ => hf x) (mem_univ _)

/-- Partition the average over all suffix tickets into root and child draws. -/
def drawEquiv (d : ℕ) : Draw (d + 1) ≃ Ticket × (Branch → Draw d) where
  toFun D := (D none, child D)
  invFun v
    | none => v.1
    | some (i, u) => v.2 i u
  left_inv D := by funext u; rcases u with _ | ⟨i,u⟩ <;> rfl
  right_inv v := rfl

lemma avg_draw {d : ℕ} (f : Draw (d + 1) → ℝ) :
    (𝔼 D, f D) = 𝔼 b, 𝔼 v, f ((drawEquiv d).symm (b, v)) := by
  rw [← avg_prod (fun p => f ((drawEquiv d).symm p))]
  exact Fintype.expect_equiv (drawEquiv d) _ _ (by simp)

lemma avg_draw_zero (f : Draw 0 → ℝ) :
    (𝔼 D, f D) = 𝔼 b : Ticket, f (fun _ => b) := by
  let e : Draw 0 ≃ Ticket :=
    ⟨fun D => D (), fun b _ => b, fun D => by funext u; cases u; rfl, fun _ => rfl⟩
  apply Fintype.expect_equiv e
  intro D
  congr 1

omit [Fintype I] [DecidableEq I] in
lemma sum_subsets (s : Finset I) (f : ℕ → ℝ) :
    ∑ J ∈ s.powerset, f J.card =
      ∑ j ∈ range (s.card + 1), (s.card.choose j : ℝ) * f j := by
  simp only [sum_powerset_apply_card, nsmul_eq_mul]

end Tree

end

end Part

/- Tree.Bit -/
section Part

/-! # Fair bits, segment mismatches and the parity pivot -/

noncomputable section

open Finset
open scoped BigOperators

namespace Tree

lemma bit_cases (b : Bit) : b = 0 ∨ b = 1 := by
  exact (by decide : ∀ x : Bit, x = 0 ∨ x = 1) b

lemma avg_bit (f : Bit → ℝ) : (𝔼 b, f b) = (f 0 + f 1) / 2 := by
  have hu : (univ : Finset Bit) = {0, 1} := by
    ext x; simp [bit_cases]
  rw [expect_eq_sum_div_card, hu]
  norm_num

@[simp] lemma card_bit : Fintype.card Bit = 2 := ZMod.card 2

lemma stop_nonneg (b : Bit) : 0 ≤ stop b := by unfold stop; split <;> norm_num

lemma stop_mem (b : Bit) : stop b = 0 ∨ stop b = 2 := by
  unfold stop; split <;> simp

lemma stop_le (b : Bit) : stop b ≤ 2 := by
  rcases stop_mem b with h | h <;> norm_num [h]

@[simp] lemma stop_zero : stop 0 = 0 := by simp [stop]
@[simp] lemma stop_one : stop 1 = 2 := by simp [stop]
@[simp] lemma stop_avg : (𝔼 b, stop b) = 1 := by norm_num [avg_bit]

lemma avg_stop {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    (𝔼 z : I → Bit, stop (z i)) = 1 := (avg_coord i stop).trans stop_avg

lemma terminal_avg (θ : Bit) :
    (𝔼 w : Leaf, stop (θ - ∑ i, w i)) = 1 := by
  let e (w : Leaf) : Leaf := Function.update w 0 (w 0 + 1)
  have he (w : Leaf) : e (e w) = w := by
    ext j
    by_cases hj : j = 0
    · subst j
      simp only [e, Function.update_self, add_assoc,
        show (1 + 1 : Bit) = 0 from by decide, add_zero]
    · simp [e, hj]
  have hs (w : Leaf) : ∑ j, e w j = (∑ j, w j) + 1 := by
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin 31)),
      ← add_sum_erase univ w (mem_univ (0 : Fin 31))]
    have h : ∑ j ∈ univ.erase 0, e w j = ∑ j ∈ univ.erase 0, w j :=
      sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
    rw [h]; simp only [e, Function.update_self]; abel
  have h := Fintype.expect_equiv (Equiv.mk e e he he)
    (fun w => stop (θ - ∑ i, w i)) (fun w => 2 - stop (θ - ∑ i, w i)) (by
      intro w
      change stop (θ - ∑ i, w i) = 2 - stop (θ - ∑ i, e w i)
      rw [hs, ← sub_sub]
      rcases bit_cases (θ - ∑ i, w i) with h | h
      · rw [h, show (0 - 1 : Bit) = 1 from by decide, stop_zero, stop_one]
        norm_num
      · rw [h, sub_self, stop_one, stop_zero]; norm_num)
  rw [expect_sub_distrib, Fintype.expect_const] at h
  linarith

lemma leaf_avg (θ : Bit) (i : Fin 32) :
    (𝔼 w : Leaf, stop (leafBit θ w i)) = 1 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [leafBit, Fin.lastCases_last] using terminal_avg θ
  · simpa only [leafBit, Fin.lastCases_castSucc] using avg_stop j

def seg (s : Segment) : ℝ := 𝔼 j, stop (s j)

lemma seg_nonneg (s : Segment) : 0 ≤ seg s := avg_nonneg fun _ => stop_nonneg _

lemma seg_le (s : Segment) : seg s ≤ 2 :=
  expect_le univ_nonempty fun _ _ => stop_le _

lemma seg_zero_iff (s : Segment) : seg s = 0 ↔ s = 0 := by
  constructor
  · intro h
    funext j
    have hz := avg_eq_zero (f := fun i => stop (s i)) (fun _ => stop_nonneg _) h j
    rcases bit_cases (s j) with he | he
    · exact he
    · norm_num [he] at hz
  · rintro rfl; simp [seg]

lemma seg_pos_min {s : Segment} (h : s ≠ 0) : 1 / 5 ≤ seg s := by
  obtain ⟨i,hi⟩ : ∃ i, s i ≠ 0 := by
    by_contra! h'
    exact h (funext h')
  have he := avg_entry_le (f := fun i => stop (s i)) (fun _ => stop_nonneg _) i
  rw [(bit_cases (s i)).resolve_left hi, stop_one, Fintype.card_fin] at he
  unfold seg; norm_num at he; linarith

/-- The selected coordinates give a subset of the segment. -/
def ones (s : Segment) : Finset (Fin 10) := univ.filter fun i => s i = 1

def bitsEquiv : Segment ≃ Finset (Fin 10) where
  toFun := ones
  invFun J i := if i ∈ J then 1 else 0
  left_inv s := by
    funext i
    rcases bit_cases (s i) with h | h <;> simp [ones,h]
  right_inv J := by ext i; simp [ones]

lemma seg_eq (s : Segment) : seg s = (ones s).card / (5 : ℝ) := by
  unfold seg
  rw [Fintype.expect_eq_sum_div_card]
  simp only [stop, ← sum_filter, sum_const, nsmul_eq_mul, Fintype.card_fin, ones]
  norm_num; ring

lemma avg_seg_fun (f : ℝ → ℝ) :
    (𝔼 s, f (seg s)) = (∑ i ∈ range 11, (Nat.choose 10 i : ℝ) * f (i / 5)) / 1024 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, card_bit,
    Fintype.sum_equiv bitsEquiv _ (fun J => f (J.card / (5 : ℝ))) (fun s => by rw [seg_eq]; rfl)]
  have he := sum_subsets (univ : Finset (Fin 10)) (fun i => f (i / 5))
  rw [powerset_univ, card_univ, Fintype.card_fin] at he
  rw [he]; norm_num

lemma avg_seg : (𝔼 s, seg s) = 1 := by
  unfold seg; rw [expect_comm]
  simp_rw [avg_stop]; simp

lemma avg_seg_sq : (𝔼 s, seg s ^ 2) = 11 / 10 := by
  rw [avg_seg_fun (fun x => x ^ 2)]
  norm_num [sum_range_succ, Nat.choose]

end Tree

end

end Part

/- Tree.Fixed -/
section Part

/-! # Every fixed cut gives a density with controlled weight -/

noncomputable section

open Finset
open scoped BigOperators

namespace Tree

def H : ℝ := 8 / 5
def L : ℝ := 51 / 4
def M : ℝ := 21 / 4

lemma H_pos : 0 < H := by norm_num [H]
lemma L_pos : 0 < L := by norm_num [L]
lemma M_pos : 0 < M := by norm_num [M]
lemma β_pos : 0 < β := by norm_num [β]
lemma τ_pos : 0 < τ := by norm_num [τ]

lemma q_pos (j : ℕ) : 0 < q j := by
  unfold q; split <;> norm_num

lemma q_le (j : ℕ) : q j ≤ 1 := by
  unfold q; split <;> norm_num

lemma q_min (j : ℕ) : 1 / 1000000000 ≤ q j := by
  unfold q; split <;> norm_num

lemma tickets_pos (j : ℕ) : 0 < tickets j := by
  unfold tickets; split <;> norm_num

lemma ratio_pos (j : ℕ) : 0 < ratio j :=
  div_pos (q_pos j) (div_pos (by exact_mod_cast tickets_pos j) (by norm_num))

lemma ratio_sq (j : ℕ) (hj : j ≤ 5) :
    ratio j ^ 2 * 2 ^ (5 - j) * (L ^ 2) ^ j ≤ L ^ 2 := by
  interval_cases j <;> norm_num [ratio, q, tickets, L]

lemma branch_card (J : Finset Branch) : J.card ≤ 5 :=
  (card_le_univ J).trans_eq (Fintype.card_fin 5)

lemma branch_compl_card (J : Finset Branch) : Jᶜ.card = 5 - J.card := by
  rw [card_compl, Fintype.card_fin]

@[simp] lemma mem_through {c : Choice} {i : Branch} : i ∈ through c ↔ c i = none :=
  by simp [through]

def atStop (s : Segment) (o : Option (Fin 10)) : ℝ := stop (s (o.getD 0))

def inheritParity (θ : Bit) (s : Segment) : Bit := θ - ∑ j, s j

lemma suffix_step (P : Plan) {d : ℕ} (θ : Bit) (D : Draw (d + 1)) (w : Word (d + 1)) :
    suffix P θ D w =
      (∏ i ∈ (through (P.branch (D none)))ᶜ, atStop (w i).1 (P.branch (D none) i)) *
      ∏ i ∈ through (P.branch (D none)),
        suffix P (inheritParity θ (w i).1) (child D i) (w i).2 := by
  rw [suffix, ← prod_mul_prod_compl (through (P.branch (D none))) _, mul_comm]
  congr 1
  · apply prod_congr rfl
    intro i hi
    have h := mem_compl.mp hi
    rw [mem_through] at h
    cases he : P.branch (D none) i
    · contradiction
    · rfl
  · refine prod_congr rfl fun i hi => ?_
    rw [mem_through.mp hi]
    rfl

lemma suffix_avg (P : Plan) {d : ℕ} (θ : Bit) (D : Draw d) :
    (𝔼 w, suffix P θ D w) = 1 := by
  induction d generalizing θ with
  | zero =>
    simp only [suffix]
    exact leaf_avg θ (P.leaf (D ()))
  | succ d ih =>
    let f (i : Branch) (w : Segment × Word d) :=
      match P.branch (D none) i with
      | none => suffix P (θ - ∑ j, w.1 j) (child D i) w.2
      | some j => stop (w.1 j)
    refine (avg_pi f).trans ?_
    apply prod_eq_one
    intro i _
    unfold f
    cases P.branch (D none) i with
    | none =>
      rw [avg_prod]; simp only [ih, Fintype.expect_const]
    | some j =>
      rw [avg_prod]; simp only [Fintype.expect_const, avg_stop]

lemma suffix_mem (P : Plan) {d : ℕ} (θ : Bit) (D : Draw d) (w : Word d) :
    suffix P θ D w = 0 ∨ suffix P θ D w = 2 ^ count P D := by
  induction d generalizing θ with
  | zero => exact (stop_mem _).imp id (by simp [suffix, count])
  | succ d ih =>
    rw [suffix_step, count]
    let J := through (P.branch (D none))
    let g (i : Branch) := atStop (w i).1 (P.branch (D none) i)
    let f (i : Branch) := suffix P (inheritParity θ (w i).1) (child D i) (w i).2
    change (∏ i ∈ Jᶜ, g i) * (∏ i ∈ J, f i) = 0 ∨
      (∏ i ∈ Jᶜ, g i) * (∏ i ∈ J, f i) = 2 ^ (5 - J.card + ∑ i ∈ J, count P (child D i))
    by_cases hz : ∃ i ∈ Jᶜ, g i = 0
    · left; obtain ⟨i,hi,h⟩ := hz; rw [prod_eq_zero hi h, zero_mul]
    push Not at hz
    by_cases hx : ∃ i ∈ J, f i = 0
    · left; obtain ⟨i,hi,h⟩ := hx; rw [prod_eq_zero hi h, mul_zero]
    push Not at hx
    right
    rw [pow_add, ← branch_compl_card, ← prod_const, ← prod_pow_eq_pow_sum]
    congr 1
    · exact prod_congr rfl fun i hi => (stop_mem _).resolve_left (hz i hi)
    · exact prod_congr rfl fun i hi => (ih _ _ _).resolve_left (hx i hi)

lemma suffix_nonneg (P : Plan) {d : ℕ} (θ : Bit) (D : Draw d) (w : Word d) :
    0 ≤ suffix P θ D w := by
  rcases suffix_mem P θ D w with h | h
  · exact h.ge
  · rw [h]; positivity

lemma suffix_miss (P : Plan) {d : ℕ} (D : Draw d) (w : Word d)
    (h : suffixHit w) : suffix P 0 D w = 0 := by
  induction d with
  | zero =>
    change w = 0 at h
    subst w
    rw [suffix]
    change stop (leafBit 0 (0 : Leaf) (P.leaf (D ()))) = 0
    suffices ∀ i, leafBit 0 0 i = 0 by rw [this, stop_zero]
    intro i; refine Fin.lastCases ?_ (fun _ => ?_) i
    · simp only [leafBit, Fin.lastCases_last, Pi.zero_apply, sum_const_zero, sub_zero]
    · simp only [leafBit, Fin.lastCases_castSucc, Pi.zero_apply]
  | succ d ih =>
    rcases h with ⟨i, hs, hw⟩
    rw [suffix]
    refine prod_eq_zero (mem_univ i) ?_
    cases P.branch (D none) i <;> simp [hs, ih (child D i) _ hw]

lemma weight_pos (P : Plan) {d : ℕ} (D : Draw d) : 0 < weight P D := by
  induction d with
  | zero => simp [weight]
  | succ d ih =>
    rw [weight]
    exact mul_pos (ratio_pos _) (prod_pos fun i _ => ih _)

lemma one_le_charge (P : Plan) {d : ℕ} (D : Draw d) : 1 ≤ charge P D := by
  induction d with
  | zero => simp [charge]
  | succ d ih =>
    rw [charge]
    exact le_add_of_nonneg_right (div_nonneg
      (sum_nonneg fun i _ => le_trans zero_le_one (ih _)) β_pos.le)

lemma charge_pos (P : Plan) {d : ℕ} (D : Draw d) : 0 < charge P D :=
  lt_of_lt_of_le zero_lt_one (one_le_charge P D)

lemma weight_cap (P : Plan) {d : ℕ} (D : Draw d) :
    weight P D ^ 2 * 2 ^ count P D ≤ L ^ 2 := by
  induction d with
  | zero => norm_num [weight, count, L]
  | succ d ih =>
    let J := through (P.branch (D none))
    have h : ∏ i ∈ J, weight P (child D i) ^ 2 * (2 : ℝ) ^ count P (child D i) ≤
        (L ^ 2) ^ J.card := by
      rw [← prod_const]
      exact prod_le_prod (fun _ _ => by positivity) (fun _ _ => ih _)
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow] at h
    rw [count, weight]
    rw [pow_add, mul_pow, mul_mul_mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left h (by positivity)) (ratio_sq _ (branch_card J))

lemma weight_le (P : Plan) {d : ℕ} (D : Draw d) : weight P D ≤ L := by
  have h := weight_cap P D
  have h' : (1 : ℝ) ≤ 2 ^ count P D := one_le_pow₀ (by norm_num)
  nlinarith [L_pos, sq_nonneg (weight P D), mul_le_mul_of_nonneg_left h' (sq_nonneg (weight P D))]

lemma thin (P : Plan) {d : ℕ} (D : Draw d) : skipProb P D ^ 2 * 2 ^ count P D ≤ 1 := by
  have h := weight_cap P D
  have hc := one_le_charge P D
  rw [skipProb, div_pow, mul_pow, div_mul_eq_mul_div, mul_assoc]
  rw [div_le_iff₀ (by have := charge_pos P D; positivity)]
  have he : τ ^ 2 * L ^ 2 ≤ 1 := by norm_num [τ, L]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg τ)]

lemma skipProb_nonneg (P : Plan) {d : ℕ} (D : Draw d) : 0 ≤ skipProb P D :=
  div_nonneg (mul_nonneg τ_pos.le (weight_pos P D).le) (charge_pos P D).le

lemma skipProb_le_half (P : Plan) {d : ℕ} (D : Draw d) : skipProb P D ≤ 1 / 2 := by
  rw [skipProb, div_le_iff₀ (charge_pos P D)]
  have hw := weight_le P D
  have hc := one_le_charge P D
  unfold τ L at *
  linarith

lemma density_nonneg (P : Plan) {d : ℕ} (θ : Bit) (D : Draw d) (w : Full d) :
    0 ≤ density P θ D w :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr (le_trans (skipProb_le_half P D) (by norm_num)))
    (stop_nonneg _)) (mul_nonneg (skipProb_nonneg P D) (suffix_nonneg _ _ _ _))

lemma density_avg (P : Plan) {d : ℕ} (θ : Bit) (D : Draw d) :
    (𝔼 w, density P θ D w) = 1 := by
  rw [avg_prod]
  simp only [density, expect_add_distrib, Fintype.expect_const, ← mul_expect,
    suffix_avg, stop_avg]
  ring

lemma density_no_hit (P : Plan) {d : ℕ} (D : Draw d) (w : Full d)
    (h : hit w) : density P 0 D w = 0 := by
  rcases h with ⟨hz,hw⟩
  simp [density, hz, suffix_miss _ _ _ hw]

/-- Cut density times the likelihood ratio. -/
def W (P : Plan) {d : ℕ} (θ : Bit) (D : Draw d) (w : Word d) : ℝ :=
  weight P D * suffix P θ D w

lemma W_nonneg (P : Plan) {d : ℕ} (θ : Bit) (D : Draw d) (w : Word d) : 0 ≤ W P θ D w :=
  mul_nonneg (weight_pos P D).le (suffix_nonneg P θ D w)

lemma W_avg (P : Plan) {d : ℕ} (θ : Bit) (D : Draw d) : (𝔼 w, W P θ D w) = weight P D := by
  simp only [W, ← mul_expect, suffix_avg, mul_one]

lemma W_sq (P : Plan) {d : ℕ} (θ : Bit) (D : Draw d) :
    (𝔼 w, W P θ D w ^ 2) ≤ L ^ 2 := by
  have he (w : Word d) : W P θ D w ^ 2 = weight P D ^ 2 * 2 ^ count P D * suffix P θ D w := by
    unfold W
    rcases suffix_mem P θ D w with h | h <;> rw [h] <;> ring
  simp_rw [he, ← mul_expect, suffix_avg, mul_one]
  exact weight_cap P D

end Tree

end

end Part

/- Tree.Tickets -/
section Part

/-! # Realizing the two local choice laws with 26 fair bits -/

noncomputable section

open Finset
open scoped BigOperators

namespace Tree

abbrev Stops := Branch → Fin 10

def select (J : Finset Branch) (p : Stops) : Choice :=
  fun i => if i ∈ J then none else some (p i)

@[simp] lemma through_select (J : Finset Branch) (p : Stops) :
    through (select J p) = J := by
  ext i; simp [select]

/-- At each internal node, weighting the ticket average by the local
likelihood ratio leaves the target law and independent uniform stops. -/
structure Law (P : Plan) : Prop where
  branch : ∀ F : Choice → ℝ,
    (𝔼 b, ratio (through (P.branch b)).card * F (P.branch b)) =
      ∑ J : Finset Branch, q J.card * 𝔼 p, F (select J p)
  leaf : ∀ f : Fin 32 → ℝ, (𝔼 b, f (P.leaf b)) = 𝔼 i, f i

@[simp] lemma card_ticket : Fintype.card Ticket = 2 ^ 26 := by
  rw [Fintype.card_fun, Fintype.card_fin, card_bit]

lemma q_sum : ∑ J : Finset Branch, q J.card = 1 := by
  have h := sum_subsets (univ : Finset Branch) q
  rw [powerset_univ, card_univ, Fintype.card_fin] at h
  rw [h]; norm_num [sum_range_succ, Nat.choose, q]

lemma tickets_sum : ∑ J : Finset Branch, tickets J.card = 2 ^ 26 := by
  have h := sum_powerset_apply_card (x := (univ : Finset Branch)) tickets
  rw [powerset_univ, card_univ, Fintype.card_fin] at h
  rw [h]; decide

def multiplicity (j : ℕ) : ℕ := tickets j / 10 ^ (5 - j)

lemma tickets_split (j : ℕ) (hj : j ≤ 5) :
    10 ^ (5 - j) * multiplicity j = tickets j := by
  interval_cases j <;> decide

abbrev Live (J : Finset Branch) := ↥(Jᶜ) → Fin 10

def restrictChoice (J : Finset Branch) (p : Live J) : Choice :=
  fun i => if h : i ∈ Jᶜ then some (p ⟨i,h⟩) else none

@[simp] lemma through_restrictChoice (J : Finset Branch) (p : Live J) :
    through (restrictChoice J p) = J := by
  ext i; by_cases hi : i ∈ J <;> simp [restrictChoice, hi]

lemma restricted_avg (J : Finset Branch) (F : Choice → ℝ) :
    (𝔼 p, F (restrictChoice J p)) = 𝔼 p, F (select J p) := by
  have he := avg_restrict (fun i => i ∈ Jᶜ) (fun p => F (restrictChoice J p))
  trans (𝔼 p : Stops, F (restrictChoice J (fun i => p i)))
  · convert he.symm using 1
    congr 2; apply Subsingleton.elim
  refine avg_congr fun p => congrArg F ?_
  funext i; by_cases h : i ∈ J <;> simp [restrictChoice, select, h]

lemma card_live (J : Finset Branch) : Fintype.card (Live J) = 10 ^ (5 - J.card) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, branch_compl_card]

abbrev LocalData := Σ J : Finset Branch, Live J × Fin (multiplicity J.card)

lemma card_localData : Fintype.card LocalData = 2 ^ 26 := by
  rw [Fintype.card_sigma, ← tickets_sum]
  exact sum_congr rfl fun J _ => by
    rw [Fintype.card_prod, Fintype.card_fin, card_live, tickets_split _ (branch_card _)]

def unpack : Ticket ≃ LocalData := Fintype.equivOfCardEq (card_ticket.trans card_localData.symm)

def leafEquiv : Ticket ≃ Fin 32 × Fin (2 ^ 21) :=
  Fintype.equivOfCardEq (by rw [card_ticket, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
                            decide)

def plan : Plan where
  branch b := restrictChoice (unpack b).1 (unpack b).2.1
  leaf b := (leafEquiv b).1

lemma local_term (J : Finset Branch) (F : Choice → ℝ) :
    (∑ p : Live J × Fin (multiplicity J.card),
      ratio J.card * F (restrictChoice J p.1)) / (2 : ℝ) ^ 26 =
        q J.card * 𝔼 p, F (select J p) := by
  rw [← restricted_avg J, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, card_live]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  have h : (10 : ℝ) ^ (5 - J.card) * multiplicity J.card = tickets J.card := by
    exact_mod_cast tickets_split J.card (branch_card J)
  have ht : (tickets J.card : ℝ) ≠ 0 := by exact_mod_cast (tickets_pos _).ne'
  unfold ratio
  push_cast
  field_simp
  rw [← h]
  ring

theorem plan_law : Law plan where
  branch F := by
    let f (z : LocalData) := ratio z.1.card * F (restrictChoice z.1 z.2.1)
    have h : (𝔼 b, ratio (through (plan.branch b)).card * F (plan.branch b)) =
        𝔼 z, f z :=
      Fintype.expect_equiv unpack _ _ fun b => by simp [plan, f]
    rw [h, Fintype.expect_eq_sum_div_card, card_localData, Fintype.sum_sigma, sum_div]
    refine sum_congr rfl fun J _ => ?_
    simpa only [f, Nat.cast_pow, Nat.cast_ofNat] using local_term J F
  leaf f := by
    have h := Fintype.expect_equiv leafEquiv (fun b => f (plan.leaf b))
      (fun p => f p.1) (fun _ => rfl)
    rw [avg_prod] at h
    simpa only [Fintype.expect_const] using h

end Tree

end

end Part

/- Tree.Leaf -/
section Part

/-! # The forced final bit and a single length-32 chain -/

noncomputable section

open Finset
open scoped BigOperators

namespace Tree

def tilt (w : Leaf) : ℝ := ∑ i, (stop (w i) - 1)

lemma tilt_avg : (𝔼 w, tilt w) = 0 := by
  unfold tilt
  rw [expect_sum_comm]
  simp [expect_sub_distrib, avg_stop]

lemma tilt_cross (i j : Fin 31) :
    (𝔼 w : Leaf, (stop (w i) - 1) * (stop (w j) - 1)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [avg_coord i (fun b => (stop b - 1) * (stop b - 1))]
    norm_num [avg_bit]
  · have he := avg_pi_on (A := Bit) {i,j} (fun _ b => stop b - 1)
    simpa [h, expect_sub_distrib] using he

lemma tilt_sq : (𝔼 w, tilt w ^ 2) = 31 := by
  simp only [tilt, sq, sum_mul, mul_sum, expect_sum_comm, tilt_cross]
  simp

def finalAvg (θ : Bit) (w : Leaf) : ℝ := 𝔼 i, stop (leafBit θ w i)

lemma final_nonneg (θ : Bit) (w : Leaf) : 0 ≤ finalAvg θ w :=
  avg_nonneg fun _ => stop_nonneg _

lemma final_eq (θ : Bit) (w : Leaf) :
    finalAvg θ w = (31 + tilt w + stop (θ - ∑ i, w i)) / 32 := by
  rw [finalAvg, Fintype.expect_eq_sum_div_card, Fin.sum_univ_castSucc]
  simp only [leafBit, Fin.lastCases_castSucc, Fin.lastCases_last, tilt,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

lemma final_avg (θ : Bit) : (𝔼 w, finalAvg θ w) = 1 := by
  unfold finalAvg
  rw [expect_comm]
  simp [leaf_avg]

lemma final_sq (θ : Bit) : (𝔼 w, finalAvg θ w ^ 2) ≤ H := by
  have he (w : Leaf) : finalAvg θ w ^ 2 ≤
      (1089 + 66 * tilt w + tilt w ^ 2) / 1024 := by
    have hu : finalAvg θ w ≤ (33 + tilt w) / 32 := by
      rw [final_eq]; linarith [stop_le (θ - ∑ i, w i)]
    refine (pow_le_pow_left₀ (final_nonneg θ w) hu 2).trans (le_of_eq ?_)
    ring
  refine (avg_le he).trans ?_
  rw [avg_div_const, expect_add_distrib, expect_add_distrib, Fintype.expect_const,
    ← mul_expect, tilt_avg, tilt_sq]
  norm_num [H]

lemma final_min (w : Leaf) : 1 / 16 ≤ finalAvg 1 w := by
  by_cases h : w = 0
  · subst w
    rw [final_eq]
    norm_num [tilt]
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h'
    exact h (funext h')
  have he := avg_entry_le (f := fun i => stop (leafBit 1 w i))
    (fun _ => stop_nonneg _) i.castSucc
  rw [Fintype.card_fin] at he
  have hx : leafBit 1 w i.castSucc = 1 :=
    (Fin.lastCases_castSucc i).trans ((bit_cases (w i)).resolve_left hi)
  rw [hx, stop_one] at he
  change _ ≤ (𝔼 i, stop (leafBit 1 w i))
  norm_num at he; linarith

lemma final_inv : (𝔼 w, (finalAvg 1 w)⁻¹) ≤ M := by
  have h (w : Leaf) : (finalAvg 1 w)⁻¹ ≤ 2 + tilt w ^ 2 / 16 := by
    have hp : 0 < finalAvg 1 w := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 16) (final_min w)
    by_cases hw : -15 ≤ tilt w
    · have h' : 1 / 2 ≤ finalAvg 1 w := by
        rw [final_eq]; linarith [stop_nonneg (1 - ∑ i, w i)]
      refine le_trans (b := 2) ?_ (le_add_of_nonneg_right (by positivity))
      rw [inv_le_iff_one_le_mul₀ hp]; linarith
    · refine le_trans (b := 16) ?_ ?_
      · rw [inv_le_iff_one_le_mul₀ hp]; linarith [final_min w]
      · nlinarith
  refine (avg_le h).trans ?_
  rw [expect_add_distrib, Fintype.expect_const, avg_div_const, tilt_sq]
  norm_num [M]

lemma W_final {P : Plan} (law : Law P) (θ : Bit) (w : Word 0) :
    (𝔼 D : Draw 0, W P θ D w) = finalAvg θ w := by
  rw [avg_draw_zero]
  simp only [W, weight, suffix, one_mul]
  exact law.leaf (fun i => stop (leafBit θ w i))

end Tree

end

end Part

/- Staged.Defs -/
section Part

/-!
# A tree with independent split decisions

A step has a segment followed by a fixed number of child trees.
The order in a list of steps is from the root to the terminal chain.
The double use of a segment, first as an access point and then as a
likelihood, makes the choice of its stop position uniform in the
target law. The local tickets may use a different proposal law.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

structure Step where
  len : ℕ
  ar : ℕ
  q : ℝ
  price : ℝ
  moment : ℝ

abbrev Seq := List Step
abbrev Segment (s : Step) := Bits s.len
abbrev Branch (s : Step) := Fin s.ar

def Word : Seq → Type
  | [] => Tree.Leaf
  | s :: ss => Segment s × (Branch s → Word ss)

def Node : Seq → Type
  | [] => Unit
  | s :: ss => Option (Branch s × Node ss)

instance wordFinite : ∀ ss : Seq, Fintype (Word ss)
  | [] => inferInstanceAs (Fintype Tree.Leaf)
  | s :: ss =>
    letI := wordFinite ss
    inferInstanceAs (Fintype (Segment s × (Branch s → Word ss)))

instance wordGroup : ∀ ss : Seq, AddCommGroup (Word ss)
  | [] => inferInstanceAs (AddCommGroup Tree.Leaf)
  | s :: ss =>
    letI := wordGroup ss
    inferInstanceAs (AddCommGroup (Segment s × (Branch s → Word ss)))

instance wordInhabited (ss : Seq) : Inhabited (Word ss) := ⟨0⟩

instance nodeFinite : ∀ ss : Seq, Fintype (Node ss)
  | [] => inferInstanceAs (Fintype Unit)
  | s :: ss =>
    letI := nodeFinite ss
    inferInstanceAs (Fintype (Option (Branch s × Node ss)))

instance nodeDec : ∀ ss : Seq, DecidableEq (Node ss)
  | [] => inferInstanceAs (DecidableEq Unit)
  | s :: ss =>
    letI := nodeDec ss
    inferInstanceAs (DecidableEq (Option (Branch s × Node ss)))

def root : ∀ ss : Seq, Node ss
  | [] => ()
  | _ :: _ => none

instance nodeInhabited (ss : Seq) : Inhabited (Node ss) := ⟨root ss⟩

def depth : {ss : Seq} → Node ss → ℕ
  | [], _ => 0
  | _ :: _, none => 0
  | _ :: _, some (_,u) => depth u + 1

/-- Edges above a segment, excluding the common leading edge. -/
def start : {ss : Seq} → Node ss → ℕ
  | [], _ => 0
  | _ :: _, none => 0
  | s :: _, some (_,u) => s.len + start u

/-- Number of locations at this depth times two to the number of edges above. -/
def scale : {ss : Seq} → Node ss → ℕ
  | [], _ => 1
  | _ :: _, none => 1
  | s :: _, some (_,u) => s.ar * 2 ^ s.len * scale u

def span : Seq → ℕ
  | [] => 0
  | s :: ss => s.len + span ss

def leaves : Seq → ℕ
  | [] => 1
  | s :: ss => s.ar * leaves ss

structure Plan (t : ℕ) where
  choose : (s : Step) → Bits t → Option (Fin s.len)
  ratio : Step → Bits t → ℝ
  leaf : Bits t → Fin 32

abbrev Draw (ss : Seq) (t : ℕ) := Bridge.Draw (Node ss) t

variable {s : Step} {ss : Seq} {t : ℕ}

def below (D : Draw (s :: ss) t) (i : Branch s) : Draw ss t :=
  fun u => D (some (i,u))

def weight (P : Plan t) : {ss : Seq} → Draw ss t → ℝ
  | [], _ => 1
  | s :: ss, D => P.ratio s (D none) *
    match P.choose s (D none) with
    | some _ => 1
    | none => ∏ i : Branch s, weight P (ss := ss) (below D i)

def count (P : Plan t) : {ss : Seq} → Draw ss t → ℕ
  | [], _ => 1
  | s :: ss, D => match P.choose s (D none) with
    | some _ => 1
    | none => ∑ i : Branch s, count P (ss := ss) (below D i)

def suffix (P : Plan t) : {ss : Seq} → F → Draw ss t → Word ss → ℝ
  | [], θ, D, w => Tree.stop (Tree.leafBit θ w (P.leaf (D ())))
  | s :: ss, θ, D, w => match P.choose s (D none) with
    | some k => Tree.stop (w.1 k)
    | none => ∏ i : Branch s, suffix P (ss := ss) (θ - ∑ j, w.1 j) (below D i) (w.2 i)

def hit : {ss : Seq} → Word ss → Prop
  | [], w => w = 0
  | s :: ss, w => w.1 = 0 ∧ ∃ i : Branch s, hit (ss := ss) (w.2 i)

def model (P : Plan t) (ss : Seq) : Bridge.Model (Node ss) (Word ss) t where
  skip D := weight P D / 8
  count := count P
  suffix := suffix P
  hit w := w.1 = 0 ∧ hit w.2

end Staged

end

end Part

/- Staged.Criteria -/
section Part

/-!
# Conditions for the independent segments

There are three estimates. The first is a pointwise upper bound on the
importance weight times the square root of the number of forced-bit
patterns. The second bounds the expected square after averaging earlier
tickets. The third controls changes to a single ticket.

The price and the second moment may change at a stage boundary. A
nonbranching segment between stages resets both estimates.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

def price : Seq → ℝ
  | [] => 1.5
  | s :: _ => s.price

def moment : Seq → ℝ
  | [] => 2
  | s :: _ => s.moment

/-- Cost of a stop, rounded upwards from the square root of two. -/
def theta : ℝ := 1.414214

/-- The expected square of the averaged polynomial on one segment. -/
def second (s : Step) (x : ℝ) : ℝ :=
  1 + (1-s.q)^2 / s.len + s.q^2 * (x^s.ar - 1)

/-- The bounds take effect after a constant number of earlier tickets
have been averaged. The slack in the second moment absorbs the residual. -/
structure Regular (s : Step) (c h : ℝ) : Prop where
  len_pos : 1 ≤ s.len
  len_le : s.len ≤ 64
  ar_pos : 1 ≤ s.ar
  ar_le : s.ar ≤ 10
  sparse : 4 * s.ar ≤ 3 * 2^s.len
  q_pos : 0 < s.q
  q_le : s.q ≤ 1 / 4
  price_min : 1.5 ≤ s.price
  price_max : s.price ≤ 3
  moment_min : 1.03 ≤ s.moment
  moment_max : s.moment ≤ 2
  budget : (1 - s.q) * theta + s.q * c^s.ar < s.price
  steady : second s h + 1/10000000 ≤ s.moment
  contract : s.ar * s.q^2 * (c^2)^(s.ar - 1) ≤ 3/4
  decay : s.ar * 2^s.len * (s.q^2 * h^(s.ar - 1)) ≤ 1
  flow : s.ar * s.q ≤ 1/2

def Valid : Seq → Prop
  | [] => True
  | s :: ss => Regular s (price ss) (moment ss) ∧ Valid ss

variable {s : Step} {ss : Seq} {t : ℕ}

lemma Valid.head (v : Valid (s :: ss)) : Regular s (price ss) (moment ss) :=
  v.1

lemma Valid.tail (v : Valid (s :: ss)) : Valid ss := v.2

lemma Valid.price_min (v : Valid ss) : 1.5 ≤ price ss := by
  cases ss with
  | nil => simp [price]
  | cons s ss => exact v.head.price_min

lemma Valid.price_max (v : Valid ss) : price ss ≤ 3 := by
  cases ss with
  | nil => norm_num [price]
  | cons s ss => exact v.head.price_max

lemma Valid.moment_min (v : Valid ss) : 1.03 ≤ moment ss := by
  cases ss with
  | nil => norm_num [moment]
  | cons s ss => exact v.head.moment_min

lemma Valid.moment_max (v : Valid ss) : moment ss ≤ 2 := by
  cases ss with
  | nil => simp [moment]
  | cons s ss => exact v.head.moment_max

/-- Each ticket samples a proposal. Multiplying by the ratio restores
the target law, including a uniform stop position. -/
structure LawAt (P : Plan t) (s : Step) (c : ℝ) : Prop where
  nn : ∀ a, 0 ≤ P.ratio s a
  stop : ∀ a k, P.choose s a = some k → P.ratio s a * theta ≤ s.price
  go : ∀ a, P.choose s a = none → P.ratio s a * c^s.ar ≤ s.price
  law : ∀ f : Option (Fin s.len) → ℝ,
    (𝔼 a, P.ratio s a * f (P.choose s a)) =
      (1-s.q) * (𝔼 k, f (some k)) + s.q * f none

def Law (P : Plan t) : Seq → Prop
  | [] => ∀ f : Fin 32 → ℝ, (𝔼 a, f (P.leaf a)) = 𝔼 k, f k
  | s :: ss => LawAt P s (price ss) ∧ Law P ss

lemma Law.head {P : Plan t} (law : Law P (s :: ss)) : LawAt P s (price ss) := law.1
lemma Law.tail {P : Plan t} (law : Law P (s :: ss)) : Law P ss := law.2

/-- One step separating successive constant stages. -/
def reset : Step := ⟨64, 1, 1 / 2^33, 1.5, 1.03⟩

lemma reset_regular {c h : ℝ} (hc' : c ≤ 3)
    (hh' : h ≤ 2) : Regular reset c h := by
  constructor <;> norm_num [reset, theta, second] <;> linarith

end Staged

end

end Part

/- Staged.Hit -/
section Part

/-!
# Detecting an all-zero path

With a common segment and b children, the probability of a hit is
the probability of a zero segment times the probability of a hit in
at least one child. The transform x/(1+40x) propagates a linear lower
bound through this recursion.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

variable {s : Step} {ss : Seq} {t : ℕ}

def hitRate (ss : Seq) : ℝ := 𝔼 w : Word ss, if hit w then (1:ℝ) else 0

lemma hitRate_mem (ss : Seq) : hitRate ss ∈ Set.Icc (0:ℝ) 1 :=
  ⟨expect_nonneg fun _ _ => by split <;> norm_num,
    avg_bound fun _ => by split <;> norm_num⟩

lemma hitRate_nil : hitRate [] = 1 / 2^31 := by
  trans 𝔼 w : Word [], if w = 0 then (1:ℝ) else 0
  · apply avg_ext
    intro w
    by_cases hw : w = 0 <;> simp [hit, hw]
  rw [Fintype.expect_eq_sum_div_card]
  have hc : Fintype.card (Word []) = 2^31 := by
    change Fintype.card Tree.Leaf = _
    rw [card_bits]
  norm_num [hc]

lemma hitRate_cons (s : Step) (ss : Seq) :
    hitRate (s :: ss) = (1 - (1 - hitRate ss)^s.ar) / 2^s.len := by
  let miss (w : Word ss) : ℝ := if hit w then 0 else 1
  have hm : (𝔼 w, miss w) = 1 - hitRate ss := by
    have e (w : Word ss) : miss w = 1 - (if hit w then (1:ℝ) else 0) := by
      unfold miss
      split <;> norm_num
    simp_rw [e, expect_sub_distrib, Fintype.expect_const]
    rfl
  have he (w : Segment s × (Branch s → Word ss)) :
      (if hit (ss := s :: ss) w then (1:ℝ) else 0) =
      (if w.1 = 0 then (1:ℝ) else 0) * (1 - ∏ i, miss (w.2 i)) := by
    by_cases h : w.1 = 0
    · by_cases hh : ∃ i, hit (w.2 i)
      · obtain ⟨i,hi⟩ := hh
        have h0 := prod_eq_zero (s := univ) (f := fun i => miss (w.2 i)) (mem_univ i)
          (show miss (w.2 i) = 0 from if_pos hi)
        simp [hit, h, show ∃ i, hit (w.2 i) from ⟨i,hi⟩, h0]
      · have hall : ∀ i, miss (w.2 i) = 1 := fun i => if_neg fun hi => hh ⟨i,hi⟩
        simp [hit, h, hh, hall]
    · simp [hit, h]
  change (𝔼 w : Segment s × (Branch s → Word ss),
    if hit (ss := s :: ss) w then (1:ℝ) else 0) = _
  simp_rw [he]
  rw [Tree.avg_mul (fun u : Segment s => if u = 0 then 1 else 0)
    (fun z : Branch s → Word ss => 1 - ∏ i, miss (z i)),
    expect_sub_distrib, Fintype.expect_const, avg_coords (fun (_ : Branch s) => miss)]
  simp only [hm, prod_const, card_univ, Fintype.card_fin]
  rw [Fintype.expect_eq_sum_div_card, card_bits]
  simp
  ring

private lemma some_hit (b : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    b*x/(1+b*x) ≤ 1 - (1-x)^b := by
  have h0 := hx.1
  have h1 := hx.2
  have h : (1-x)^b * (1 + b*x) ≤ 1 := by
    calc
      _ ≤ (1-x)^b * (1+x)^b := mul_le_mul_of_nonneg_left
        (one_add_mul_le_pow (by linarith : -2 ≤ x) b) (pow_nonneg (by linarith) b)
      _ = ((1-x)*(1+x))^b := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  rw [div_le_iff₀ (by positivity)]
  linarith

private def shrink (x : ℝ) : ℝ := x / (1 + 40*x)

private lemma shrink_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : shrink x ≤ shrink y := by
  have hy := hx.trans h
  rw [shrink, shrink, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma shrink_step (v : Valid (s :: ss)) :
    s.ar / (2:ℝ)^s.len * shrink (hitRate ss) ≤ shrink (hitRate (s :: ss)) := by
  let x := hitRate ss
  have hx : 0 ≤ x := (hitRate_mem ss).1
  have hb : (s.ar:ℝ) ≤ 10 := by exact_mod_cast v.head.ar_le
  have hr : 4 * (s.ar:ℝ) ≤ 3 * 2^s.len := by exact_mod_cast v.head.sparse
  rw [hitRate_cons]
  refine le_trans ?_ (shrink_mono (by positivity)
    (div_le_div_of_nonneg_right (some_hit s.ar (hitRate_mem ss)) (by positivity)))
  change (s.ar:ℝ) / 2^s.len * shrink x ≤ shrink (s.ar*x/(1+s.ar*x)/2^s.len)
  have hc : s.ar * (2:ℝ)^s.len + 40*s.ar ≤ 40 * 2^s.len := by
    linarith [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (2:ℝ)^s.len)]
  unfold shrink
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (s.ar:ℝ)*x^2)]

private lemma hitRate_lower (v : Valid ss) :
    (leaves ss : ℝ) / 2^span ss / 2^39 ≤ shrink (hitRate ss) := by
  induction ss with
  | nil => norm_num [leaves, span, hitRate_nil, shrink]
  | cons s ss ih =>
    refine le_trans ?_ (shrink_step v)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih v.tail) (by positivity))
    rw [leaves, span, Nat.cast_mul, pow_add]
    exact le_of_eq (by ring)

lemma hit_prob (v : Valid ss) (P : Plan t) :
    (leaves ss : ℝ) / 2^span ss / 2^40 ≤ 𝔼 w, if (model P ss).hit w then (1:ℝ) else 0 := by
  rw [avg_product, Tree.avg_bit]
  simp only [model, one_ne_zero, true_and, false_and, ite_false, Fintype.expect_const, add_zero]
  change _ ≤ hitRate ss / 2
  have h := (hitRate_mem ss).1
  have h' : shrink (hitRate ss) ≤ hitRate ss :=
    div_le_self h (by linarith)
  linarith [(hitRate_lower v).trans h']

end Staged

end

end Part

/- Staged.Eta -/
section Part

/-! # The uniform lower bound on the probability of a pulse hit -/

noncomputable section
namespace Staged

def eta (ss : Seq) : ℝ := (leaves ss : ℝ) / 2 ^ span ss / 2^40

end Staged

end

end Part

/- Staged.Segment -/
section Part

/-!
# Mismatches in a segment

The bit under the stop density has mean one and variance one.
Averaging over the possible positions divides the variance by
the length of the segment.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

variable {s : Step} {ss : Seq} {t : ℕ}

open Tree (stop)

def mismatch (x : Segment s) : ℝ := 𝔼 i, stop (x i)

lemma mismatch_nonneg (x : Segment s) : 0 ≤ mismatch x :=
  Tree.avg_nonneg fun _ => Tree.stop_nonneg _

@[simp] lemma mismatch_zero (s : Step) : mismatch (0 : Segment s) = 0 := by
  simp [mismatch]

lemma mismatch_min {x : Segment s} (hx : x ≠ 0) : 2 ≤ s.len * mismatch x := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h'
    exact hx (funext h')
  have : Nonempty (Fin s.len) := ⟨i⟩
  have he := Tree.avg_entry_le (f := fun i => stop (x i)) (fun _ => Tree.stop_nonneg _) i
  rw [(Tree.bit_cases (x i)).resolve_left hi, Tree.stop_one, Fintype.card_fin] at he
  exact he

lemma mismatch_price {x : Segment s} (hx : x ≠ 0) {c h : ℝ} (v : Regular s c h) :
    1 / 64 ≤ (1 - s.q) * mismatch x := by
  have hb : (s.len : ℝ) ≤ 64 := by exact_mod_cast v.len_le
  have hw : 2 ≤ 64 * mismatch x :=
    (mismatch_min hx).trans (mul_le_mul_of_nonneg_right hb (mismatch_nonneg _))
  nlinarith [v.q_le, mismatch_nonneg x]

lemma expect_mismatch (s : Step) (h : 1 ≤ s.len) :
    (𝔼 x : Segment s, mismatch x) = 1 := by
  have : NeZero s.len := ⟨by omega⟩
  unfold mismatch
  rw [expect_comm]
  simp_rw [Tree.avg_stop]
  simp

lemma centered_cross (i j : Fin s.len) :
    (𝔼 x : Segment s, (stop (x i) - 1) * (stop (x j) - 1)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [Tree.avg_coord i (fun b => (stop b - 1) * (stop b - 1))]
    norm_num [Tree.avg_bit]
  · have he := Tree.avg_pi_on (A := F) {i,j} (fun _ b => stop b - 1)
    simpa [h, expect_sub_distrib] using he

lemma mismatch_sq (s : Step) (h : 1 ≤ s.len) :
    (𝔼 x : Segment s, mismatch x ^ 2) = 1 + 1 / s.len := by
  have hn : (0 : ℝ) < s.len := by exact_mod_cast h
  have h1 : (𝔼 x : Segment s, (∑ i, (stop (x i) - 1)) ^ 2) = s.len := by
    simp only [sq, sum_mul, mul_sum, expect_sum_comm, centered_cross (s := s)]
    simp
  have he (x : Segment s) : (mismatch x - 1)^2 =
      (∑ i, (stop (x i) - 1)) ^ 2 / (s.len : ℝ)^2 := by
    rw [mismatch, Fintype.expect_eq_sum_div_card, sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  have h2 : (𝔼 x : Segment s, (mismatch x - 1)^2) = 1 / (s.len : ℝ) := by
    simp_rw [he]
    rw [Tree.avg_div_const, h1]
    field_simp
  simp only [sub_sq, mul_one, one_pow, expect_add_distrib, expect_sub_distrib,
    ← mul_expect, expect_mismatch s h, Fintype.expect_const] at h2
  linarith

def ones (x : Segment s) : Finset (Fin s.len) := univ.filter fun i => x i = 1

def bitsEquiv (s : Step) : Segment s ≃ Finset (Fin s.len) where
  toFun := ones
  invFun J i := if i ∈ J then 1 else 0
  left_inv x := by
    funext i
    rcases Tree.bit_cases (x i) with h | h <;> simp [ones,h]
  right_inv J := by ext i; simp [ones]

lemma mismatch_eq (x : Segment s) : mismatch x = 2 * (ones x).card / (s.len : ℝ) := by
  unfold mismatch
  rw [Fintype.expect_eq_sum_div_card]
  simp only [stop, ← sum_filter, sum_const, nsmul_eq_mul, Fintype.card_fin, ones]
  ring

lemma expect_mismatch_fun (s : Step) (f : ℝ → ℝ) :
    (𝔼 x : Segment s, f (mismatch x)) =
    (∑ i ∈ range (s.len + 1), (s.len.choose i : ℝ) * f (2 * i / s.len)) / 2^s.len := by
  rw [Fintype.expect_eq_sum_div_card, card_bits,
    Fintype.sum_equiv (bitsEquiv s) _ (fun J => f (2 * J.card / (s.len : ℝ)))
      (fun x => by rw [mismatch_eq]; rfl)]
  have he := Tree.sum_subsets (univ : Finset (Fin s.len)) (fun i => f (2 * i / s.len))
  rw [powerset_univ, card_univ, Fintype.card_fin] at he
  rw [he]; norm_cast

end Staged

end

end Part

/- Tree.Patch -/
section Part

/-! # Resampling arbitrary sets of independent tickets -/

noncomputable section

open Finset
open scoped BigOperators

namespace Tree

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]

def patch (E : Finset I) (D b : I → A) : I → A := fun i => if i ∈ E then b i else D i

def resample (E : Finset I) (f : (I → A) → ℝ) (D : I → A) : ℝ :=
  𝔼 b, f (patch E D b)

omit [Fintype I] [Fintype A] [Nonempty A] in
lemma patch_patch (E : Finset I) (D b : I → A) :
    patch E (patch E D b) (patch E b D) = D := by
  ext i; by_cases hi : i ∈ E <;> simp [patch, hi]

lemma resample_avg (E : Finset I) (f : (I → A) → ℝ) :
    (𝔼 D, resample E f D) = 𝔼 D, f D := by
  let e (z : (I → A) × (I → A)) := (patch E z.1 z.2, patch E z.2 z.1)
  have he (z) : e (e z) = z := by simp only [e, patch_patch]
  have h := Fintype.expect_equiv (Equiv.mk e e he he)
    (fun z => f (patch E z.1 z.2)) (fun z => f z.1) (fun _ => rfl)
  simpa only [avg_prod, Fintype.expect_const, resample] using h

omit [Nonempty A] in
@[simp] lemma resample_univ (f : (I → A) → ℝ) (D : I → A) :
    resample univ f D = 𝔼 x, f x := by
  refine avg_congr fun b => congrArg f ?_
  funext i; simp [patch]

lemma resample_one (i : I) (f : (I → A) → ℝ) (D : I → A) :
    resample {i} f D = 𝔼 a, f (Function.update D i a) := by
  rw [← avg_coord i (fun a => f (Function.update D i a))]
  refine avg_congr fun v => congrArg f ?_
  ext j
  by_cases hj : j = i
  · subst j; simp [patch]
  · simp [patch, hj]

lemma avg_replace (i : I) (f : (I → A) → ℝ) :
    (𝔼 D, 𝔼 a, f (Function.update D i a)) = 𝔼 D, f D := by
  simp_rw [← resample_one]
  exact resample_avg _ _

lemma resample_insert (E : Finset I) (i : I) (f : (I → A) → ℝ) (D : I → A) :
    resample (insert i E) f D = 𝔼 a, resample E f (Function.update D i a) := by
  unfold resample
  rw [expect_comm (ι := A)]
  have he (v : I → A) (a : A) :
      patch E (Function.update D i a) v =
        patch (insert i E) D (Function.update v i (if i ∈ E then v i else a)) := by
    funext j
    by_cases hj : j = i
    · subst j; by_cases hi : i ∈ E <;> simp [patch, hi]
    · simp [patch, hj]
  by_cases hi : i ∈ E
  · simp only [he, hi, ite_true, Function.update_eq_self, Fintype.expect_const]
  · simp only [he, hi, ite_false]
    exact (avg_replace i (fun v => f (patch (insert i E) D v))).symm

lemma resample_entry (E : Finset I) (i : I) {f : (I → A) → ℝ} (hf : ∀ D, 0 ≤ f D)
    (D : I → A) :
    resample E f D ≤ (Fintype.card A : ℝ) * resample (insert i E) f D := by
  rw [resample_insert]
  have h := avg_entry_le (f := fun a => resample E f (Function.update D i a))
    (fun _ => avg_nonneg fun _ => hf _) (D i)
  simpa only [Function.update_eq_self] using h

lemma resample_sq (E : Finset I) (f : (I → A) → ℝ) :
    (𝔼 D, resample E f D ^ 2) ≤ 𝔼 D, f D ^ 2 := by
  rw [← resample_avg E (fun D => f D ^ 2)]
  exact avg_le fun _ => avg_sq _

variable {d : ℕ}

def stepNode (i : Branch) (u : Node d) : Node (d + 1) := some (i,u)

@[simp] lemma stepNode_inj {i j : Branch} {u v : Node d} :
    stepNode i u = stepNode j v ↔ i = j ∧ u = v := by
  change some (i,u) = some (j,v) ↔ _
  simp

@[simp] lemma depth_step (i : Branch) (u : Node d) :
    depth (stepNode i u) = depth u + 1 := rfl

def below (E : Finset (Node (d + 1))) (i : Branch) : Finset (Node d) :=
  univ.filter fun u => stepNode i u ∈ E

@[simp] lemma mem_below {E : Finset (Node (d + 1))} {i : Branch} {u : Node d} :
    u ∈ below E i ↔ stepNode i u ∈ E := by simp [below]

lemma patch_child (E : Finset (Node (d + 1))) (D b : Draw (d + 1)) (i : Branch) :
    child (patch E D b) i = patch (below E i) (child D i) (child b i) := by
  funext u
  change patch E D b (stepNode i u) = _
  by_cases hu : u ∈ below E i
  · rw [patch, if_pos (mem_below.mp hu), patch, if_pos hu]; rfl
  · rw [patch, if_neg (mt mem_below.mpr hu), patch, if_neg hu]; rfl

lemma below_insert_eq (E : Finset (Node (d + 1))) (i : Branch) (u : Node d) :
    below (insert (stepNode i u) E) i = insert u (below E i) := by
  ext v; simp

lemma below_insert_ne (E : Finset (Node (d + 1))) {i j : Branch} (hi : j ≠ i) (u : Node d) :
    below (insert (stepNode i u) E) j = below E j := by
  ext v; simp [hi]

/-- Joint ticket and word second moment contracts on taking a partial average. -/
def joint {d : ℕ} (f : Draw d → Word d → ℝ) : ℝ :=
  𝔼 D, 𝔼 w, f D w

lemma joint_resample (E : Finset (Node d)) (f : Draw d → Word d → ℝ) :
    joint (fun D w => resample E (fun b => f b w) D) = joint f := by
  unfold joint
  rw [expect_comm, expect_comm (f := fun D w => f D w)]
  exact avg_congr fun _ => resample_avg _ _

lemma joint_resample_sq (E : Finset (Node d)) (f : Draw d → Word d → ℝ) :
    joint (fun D w => resample E (fun b => f b w) D ^ 2) ≤ joint (fun D w => f D w ^ 2) := by
  unfold joint
  rw [expect_comm, expect_comm (f := fun D w => f D w ^ 2)]
  exact avg_le fun _ => resample_sq _ _

end Tree

end

end Part

/- Staged.Fixed -/
section Part

/-!
# A fixed cut

At a fixed draw, the suffix is the density of uniform answers subject
to a list of forced mismatches. The price bound pays for their number
as well as for the likelihood ratio.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

variable {s : Step} {ss : Seq} {t : ℕ} {P : Plan t}

def drawEquiv (s : Step) (ss : Seq) (t : ℕ) :
    Draw (s :: ss) t ≃ Bits t × (Branch s → Draw ss t) where
  toFun D := (D none, below D)
  invFun v
    | none => v.1
    | some (i, u) => v.2 i u
  left_inv D := by funext u; rcases u with _ | ⟨i,u⟩ <;> rfl
  right_inv v := rfl

lemma avg_draw (f : Draw (s :: ss) t → ℝ) :
    (𝔼 D, f D) = 𝔼 b, 𝔼 v, f ((drawEquiv s ss t).symm (b, v)) := by
  rw [← Tree.avg_prod (fun p => f ((drawEquiv s ss t).symm p))]
  exact Fintype.expect_equiv (drawEquiv s ss t) _ _ (by simp)

lemma avg_draw_zero (f : Draw [] t → ℝ) :
    (𝔼 D, f D) = 𝔼 b : Bits t, f (fun _ => b) := by
  let e : Draw [] t ≃ Bits t :=
    ⟨fun D => D (), fun b _ => b, fun D => by funext u; cases u; rfl, fun _ => rfl⟩
  apply Fintype.expect_equiv e
  intro D
  congr 1

lemma suffix_avg (P : Plan t) (θ : F) (D : Draw ss t) :
    (𝔼 w, suffix P θ D w) = 1 := by
  induction ss generalizing θ with
  | nil => exact Tree.leaf_avg θ (P.leaf (D ()))
  | cons s ss ih =>
    change (𝔼 w : Segment s × (Branch s → Word ss), suffix P θ D w) = _
    refine (Tree.avg_prod (fun w : Segment s × (Branch s → Word ss) => suffix P θ D w)).trans ?_
    simp only [suffix]
    cases P.choose s (D none) with
    | some k => simp only [Fintype.expect_const, Tree.avg_stop]
    | none =>
      have he (x : Segment s) :
          (𝔼 v : Branch s → Word ss,
            ∏ i, suffix P (θ - ∑ j, x j) (below D i) (v i)) = 1 := by
        rw [Tree.avg_pi (fun i z => suffix P (θ - ∑ j, x j) (below D i) z)]
        simp [ih]
      simp only [he, Fintype.expect_const]

lemma suffix_mem (P : Plan t) (θ : F) (D : Draw ss t) (w : Word ss) :
    suffix P θ D w = 0 ∨ suffix P θ D w = 2 ^ count P D := by
  induction ss generalizing θ with
  | nil => simpa only [suffix,count,pow_one] using
      Tree.stop_mem (Tree.leafBit θ w (P.leaf (D ())))
  | cons s ss ih =>
    rw [suffix, count]
    cases P.choose s (D none) with
    | some k => simpa only [pow_one] using Tree.stop_mem (w.1 k)
    | none =>
      let f (i : Branch s) := suffix P (θ - ∑ j, w.1 j) (below D i) (w.2 i)
      by_cases hx : ∃ i, f i = 0
      · obtain ⟨i,hi⟩ := hx
        exact Or.inl (prod_eq_zero (mem_univ i) hi)
      push Not at hx
      right
      simp only [← prod_pow_eq_pow_sum]
      exact prod_congr rfl fun i _ => (ih _ _ _).resolve_left (hx i)

lemma suffix_nn (P : Plan t) (θ : F) (D : Draw ss t) (w : Word ss) :
    0 ≤ suffix P θ D w := by
  rcases suffix_mem P θ D w with h | h
  · exact h.ge
  · rw [h]; positivity

lemma suffix_hit (P : Plan t) (D : Draw ss t) (w : Word ss)
    (h : hit w) : suffix P 0 D w = 0 := by
  induction ss with
  | nil =>
    change w = 0 at h
    subst w
    rw [suffix]
    change Tree.stop (Tree.leafBit 0 (0 : Tree.Leaf) (P.leaf (D ()))) = 0
    suffices ∀ i, Tree.leafBit 0 0 i = 0 by rw [this, Tree.stop_zero]
    intro i
    refine Fin.lastCases ?_ (fun _ => ?_) i
    · simp only [Tree.leafBit, Fin.lastCases_last, Pi.zero_apply, sum_const_zero, sub_zero]
    · simp only [Tree.leafBit, Fin.lastCases_castSucc, Pi.zero_apply]
  | cons s ss ih =>
    rcases h with ⟨hs,i,hw⟩
    rw [suffix, hs]
    cases P.choose s (D none) with
    | some k => exact Tree.stop_zero
    | none =>
      simp only [Pi.zero_apply, sum_const_zero, sub_zero]
      exact prod_eq_zero (mem_univ i) (ih _ _ hw)

lemma weight_nn (law : Law P ss) (D : Draw ss t) : 0 ≤ weight P D := by
  induction ss with
  | nil => simp [weight]
  | cons s ss ih =>
    rw [weight]
    apply mul_nonneg (law.head.nn _)
    split
    · norm_num
    · exact prod_nonneg fun _ _ => ih law.tail _

lemma weight_avg (hval : Valid ss) (law : Law P ss) : (𝔼 D : Draw ss t, weight P D) = 1 := by
  induction ss with
  | nil => simp [weight]
  | cons s ss ih =>
    rw [avg_draw]
    trans 𝔼 a, P.ratio s a * (fun _ => (1:ℝ)) (P.choose s a)
    · apply Tree.avg_congr
      intro a
      change (𝔼 v : Branch s → Draw ss t, P.ratio s a *
        match P.choose s a with
        | some _ => (1 : ℝ)
        | none => ∏ i, weight P (v i)) = _
      cases P.choose s a with
      | some k => simp
      | none =>
        simp only [← mul_expect, Tree.avg_pi (fun (_ : Branch s) D => weight P (ss:=ss) D),
          ih hval.tail law.tail, prod_const_one]
    have : NeZero s.len := ⟨Nat.ne_of_gt hval.head.len_pos⟩
    refine (law.head.law (fun _ => 1)).trans ?_
    rw [Fintype.expect_const, mul_one, mul_one]
    ring

lemma price_bound (v : Valid ss) (law : Law P ss) (D : Draw ss t) :
    weight P D ^ 2 * 2 ^ count P D ≤ price ss ^ 2 := by
  induction ss with
  | nil => norm_num [weight,count,price]
  | cons s ss ih =>
    rw [weight, count, price]
    cases e : P.choose s (D none) with
    | some k =>
      have ht := law.head.stop _ _ e
      have hn := law.head.nn (D none)
      have ht' : 0 ≤ theta := by norm_num [theta]
      have h := pow_le_pow_left₀ (mul_nonneg hn ht') ht 2
      rw [mul_pow] at h
      simpa only [mul_one, pow_one] using
        (mul_le_mul_of_nonneg_left (show 2 ≤ theta ^ 2 by norm_num [theta])
          (sq_nonneg (P.ratio s (D none)))).trans h
    | none =>
      have hg := law.head.go _ e
      have hn := law.head.nn (D none)
      have hp : 0 ≤ price ss := by linarith [v.tail.price_min]
      have h := pow_le_pow_left₀ (mul_nonneg hn (pow_nonneg hp _)) hg 2
      rw [mul_pow, pow_right_comm, ← Fintype.card_fin s.ar, ← card_univ, ← prod_const] at h
      simp only [mul_pow, mul_assoc, ← prod_pow_eq_pow_sum, ← Finset.prod_pow,
        ← prod_mul_distrib]
      refine le_trans ?_ h
      exact mul_le_mul_of_nonneg_left (prod_le_prod (fun i _ => by positivity)
        (fun i _ => ih v.tail law.tail (below D i))) (sq_nonneg _)

lemma weight_le (v : Valid ss) (law : Law P ss) (D : Draw ss t) :
    weight P D ≤ 3 := by
  have h := price_bound v law D
  have h' := le_mul_of_one_le_right (sq_nonneg (weight P D))
    (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=count P D))
  nlinarith [v.price_max, v.price_min]

private lemma count_sq (n : ℕ) : (n : ℝ)^2 ≤ 4 * 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases le_or_gt n 3 with h | h
    · interval_cases n <;> norm_num
    have hn : (4:ℝ) ≤ n := by exact_mod_cast h
    rw [Nat.cast_succ, pow_succ (2 : ℝ)]
    nlinarith

lemma thin (v : Valid ss) (law : Law P ss) (D : Draw ss t) :
    weight P D / 8 * (count P D : ℝ) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (count_sq (count P D)) (sq_nonneg (weight P D))
  rw [← mul_pow] at h
  have h' : (weight P D * (count P D : ℝ))^2 ≤ 4 * price ss ^ 2 :=
    h.trans (by linarith [price_bound v law D])
  nlinarith [v.price_min,v.price_max]

theorem bounds (v : Valid ss) (law : Law P ss) {C : ℝ} (h : 1 ≤ C) :
    Bridge.Bounds (model P ss) C (eta ss) where
  one_le := h
  skip_range D := ⟨div_nonneg (weight_nn law D) (by norm_num),
    show weight P D / 8 ≤ 1 by linarith [weight_le v law D]⟩
  thin D := (thin v law D).trans h
  suffix_nonneg := suffix_nn P
  suffix_bound θ D w := by
    change suffix P θ D w ≤ 2 ^ count P D
    rcases suffix_mem P θ D w with e | e
    · rw [e]; positivity
    · exact e.le
  suffix_avg := suffix_avg P
  no_hit D w hw := by
    rcases hw with ⟨h0,h1⟩
    simp only [Bridge.Model.density, model, h0, Tree.stop_zero, sub_zero,
      suffix_hit P D _ h1, mul_zero, add_zero]
  hit_prob := hit_prob v P

end Staged

end

end Part

/- Staged.Average -/
section Part

/-!
# Partial averages

Resampling all the earlier tickets leaves a polynomial in independent
subtree densities. Resampling every ticket gives the density used in
the inverse moment estimate.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

variable {s : Step} {ss : Seq} {t : ℕ} {P : Plan t}

def child (i : Branch s) (u : Node ss) : Node (s :: ss) := some (i,u)

@[simp] lemma child_inj {i j : Branch s} {u v : Node ss} :
    child i u = child j v ↔ i = j ∧ u = v := by
  change some (i,u) = some (j,v) ↔ _
  simp

@[simp] lemma depth_child (i : Branch s) (u : Node ss) :
    depth (child i u) = depth u + 1 := rfl

def part (E : Finset (Node (s :: ss))) (i : Branch s) : Finset (Node ss) :=
  univ.filter fun u => child i u ∈ E

@[simp] lemma mem_part {E : Finset (Node (s :: ss))} {i : Branch s} {u : Node ss} :
    u ∈ part E i ↔ child i u ∈ E := by simp [part]

lemma patch_below (E : Finset (Node (s :: ss))) (D b : Draw (s :: ss) t) (i : Branch s) :
    below (Tree.patch E D b) i = Tree.patch (part E i) (below D i) (below b i) := by
  funext u
  change Tree.patch E D b (child i u) = _
  by_cases hu : u ∈ part E i
  · rw [Tree.patch, if_pos (mem_part.mp hu), Tree.patch, if_pos hu]; rfl
  · rw [Tree.patch, if_neg (mt mem_part.mpr hu), Tree.patch, if_neg hu]; rfl

lemma part_insert_eq (E : Finset (Node (s :: ss))) (i : Branch s) (u : Node ss) :
    part (insert (child i u) E) i = insert u (part E i) := by
  ext v; simp

lemma part_insert_ne (E : Finset (Node (s :: ss))) {i j : Branch s} (hi : j ≠ i) (u : Node ss) :
    part (insert (child i u) E) j = part E j := by
  ext v; simp [hi]

def Early (k : ℕ) (E : Finset (Node ss)) : Prop :=
  ∀ u, depth u < k → u ∈ E

@[simp] lemma depth_root (ss : Seq) : depth (root ss) = 0 := by cases ss <;> rfl

lemma Early.root_mem {k : ℕ} {E : Finset (Node ss)} (h : Early (k+1) E) :
    root ss ∈ E := h _ (by simp)

lemma Early.part {k : ℕ} {E : Finset (Node (s :: ss))} (h : Early (k+1) E) (i : Branch s) :
    Early k (Staged.part E i) := by
  intro u hu
  exact mem_part.mpr (h _ (by simpa using hu))

def Y (P : Plan t) (θ : F) (D : Draw ss t) (w : Word ss) : ℝ :=
  weight P D * suffix P θ D w

def U (P : Plan t) (θ : F) (E : Finset (Node ss)) (D : Draw ss t) (w : Word ss) : ℝ :=
  Tree.resample E (fun b => Y P θ b w) D

def phi (P : Plan t) (θ : F) (w : Word ss) : ℝ := 𝔼 D, Y P θ D w

lemma Y_nn (law : Law P ss) (θ : F) (D : Draw ss t) (w : Word ss) :
    0 ≤ Y P θ D w := mul_nonneg (weight_nn law _) (suffix_nn P θ D w)

lemma U_nn (law : Law P ss) (θ : F) (E : Finset (Node ss)) (D : Draw ss t) (w : Word ss) :
    0 ≤ U P θ E D w := Tree.avg_nonneg fun _ => Y_nn law θ _ w

lemma phi_nn (law : Law P ss) (θ : F) (w : Word ss) :
    0 ≤ phi P θ w := Tree.avg_nonneg fun _ => Y_nn law θ _ w

@[simp] lemma U_univ (P : Plan t) (θ : F) (D : Draw ss t) (w : Word ss) :
    U P θ univ D w = phi P θ w := Tree.resample_univ _ _

lemma phi_nil (law : Law P []) (θ : F) (w : Word []) :
    phi P θ w = Tree.finalAvg θ w := by
  rw [phi, avg_draw_zero]
  simp only [Y, weight, suffix, one_mul]
  exact law (fun i => Tree.stop (Tree.leafBit θ w i))

def inherit (θ : F) (x : Segment s) : F := θ - ∑ j, x j

lemma Y_cons (P : Plan t) (θ : F) (D : Draw (s :: ss) t) (w : Word (s :: ss)) :
    Y P θ D w = P.ratio s (D none) *
      match P.choose s (D none) with
      | some k => Tree.stop (w.1 k)
      | none => ∏ i : Branch s, Y P (inherit θ w.1) (below D i) (w.2 i) := by
  rw [Y, weight, suffix]
  cases P.choose s (D none) <;> simp [Y, inherit, prod_mul_distrib, mul_assoc]

lemma U_cons (law : Law P (s :: ss)) (θ : F) (E : Finset (Node (s :: ss)))
    (h : root (s :: ss) ∈ E) (D : Draw (s :: ss) t) (w : Word (s :: ss)) :
    U P θ E D w = (1-s.q) * mismatch w.1 +
      s.q * ∏ i : Branch s, U P (inherit θ w.1) (part E i) (below D i) (w.2 i) := by
  let f : Option (Fin s.len) → ℝ
    | some k => Tree.stop (w.1 k)
    | none => ∏ i : Branch s, U P (inherit θ w.1) (part E i) (below D i) (w.2 i)
  refine Eq.trans ?_ (law.head.law f)
  rw [U, Tree.resample, avg_draw]
  apply Tree.avg_congr
  intro a
  let g (i : Branch s) (b : Draw ss t) :=
    Y P (inherit θ w.1) (Tree.patch (part E i) (below D i) b) (w.2 i)
  trans 𝔼 z : Branch s → Draw ss t, P.ratio s a *
    match P.choose s a with
    | some k => Tree.stop (w.1 k)
    | none => ∏ i, g i (z i)
  · apply Tree.avg_congr
    intro z
    let b := (drawEquiv s ss t).symm (a,z)
    have he : Tree.patch E D b none = a := by
      change Tree.patch E D b (root (s :: ss)) = a
      rw [Tree.patch, if_pos h]; rfl
    rw [Y_cons, he]
    cases P.choose s a with
    | some _ => rfl
    | none =>
      simp only [patch_below]
      rfl
  · cases P.choose s a with
    | some _ => simp [f]
    | none =>
      simp only [← mul_expect, Tree.avg_pi g]
      rfl

lemma phi_cons (law : Law P (s :: ss)) (θ : F) (w : Word (s :: ss)) :
    phi P θ w = (1-s.q) * mismatch w.1 +
      s.q * ∏ i : Branch s, phi P (inherit θ w.1) (w.2 i) := by
  have hu (i : Branch s) : part (ss:=ss) univ i = univ := by ext; simp
  simpa only [hu, U_univ] using
    U_cons law θ univ (mem_univ _) 0 w

lemma phi_pos (v : Valid ss) (law : Law P ss) (w : Word ss) :
    0 < phi P 1 w := by
  induction ss with
  | nil => rw [phi_nil law]; exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 16) (Tree.final_min w)
  | cons s ss ih =>
    rw [phi_cons law]
    by_cases hw : w.1 = 0
    · simp only [hw, inherit, Pi.zero_apply, sum_const_zero, sub_zero, mismatch_zero,
        mul_zero, zero_add]
      exact mul_pos v.head.q_pos (prod_pos fun i _ => ih v.tail law.tail _)
    · exact add_pos_of_pos_of_nonneg (by linarith [mismatch_price hw v.head])
        (mul_nonneg v.head.q_pos.le (prod_nonneg fun i _ => phi_nn law.tail _ _))

lemma phi_avg (v : Valid ss) (law : Law P ss) (θ : F) :
    (𝔼 w : Word ss, phi P θ w) = 1 := by
  unfold phi Y
  rw [expect_comm]
  simp_rw [← mul_expect, suffix_avg, mul_one]
  exact weight_avg v law

lemma U_avg (v : Valid ss) (law : Law P ss) (θ : F) (E : Finset (Node ss)) :
    (𝔼 D, 𝔼 w, U P θ E D w) = 1 := by
  rw [expect_comm]
  refine Eq.trans ?_ (phi_avg v law θ)
  exact Tree.avg_congr fun _ => Tree.resample_avg _ _

lemma U_sq (v : Valid ss) (law : Law P ss) (θ : F) (E : Finset (Node ss)) :
    (𝔼 D, 𝔼 w, U P θ E D w ^ 2) ≤ price ss ^ 2 := by
  trans 𝔼 D : Draw ss t, 𝔼 w, Y P θ D w ^ 2
  · rw [expect_comm, expect_comm (f:=fun D w => Y P θ D w ^ 2)]
    exact Tree.avg_le fun _ => Tree.resample_sq _ _
  refine avg_bound fun D => ?_
  have he (w : Word ss) : Y P θ D w ^ 2 =
      (weight P D ^ 2 * 2 ^ count P D) * suffix P θ D w := by
    unfold Y
    rcases suffix_mem P θ D w with h | h <;> rw [h] <;> ring
  simp_rw [he, ← mul_expect, suffix_avg, mul_one]
  exact price_bound v law D

end Staged

end

end Part

/- Staged.Second -/
section Part

/-!
# A uniform second moment after averaging the first seventy levels

The exact second moment at an interior node is affine in the product
of the second moments of the children. The derivative of the scalar
upper bound on the relevant interval is at most three quarters.
The slack in the stage condition absorbs the error after seventy steps.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

variable {s : Step} {ss : Seq} {t : ℕ} {P : Plan t}

def subtrees (P : Plan t) (θ : F) (E : Finset (Node (s :: ss)))
    (d : Branch s → Draw ss t) (w : Branch s → Word ss) : ℝ :=
  ∏ i : Branch s, U P θ (part E i) (d i) (w i)

lemma subtrees_avg (v : Valid ss) (law : Law P ss) (θ : F) (E : Finset (Node (s :: ss))) :
    (𝔼 d, 𝔼 w, subtrees P θ E d w) = 1 := by
  unfold subtrees
  rw [Tree.avg_twist_pi (fun i D w => U P θ (part E i) D w)]
  simp [U_avg v law]

lemma subtrees_sq (θ : F) (E : Finset (Node (s :: ss))) {m : ℝ}
    (h : ∀ i : Branch s, (𝔼 D, 𝔼 w, U P θ (part E i) D w ^ 2) ≤ m) :
    (𝔼 d, 𝔼 w, subtrees P θ E d w ^ 2) ≤ m^s.ar := by
  simp only [subtrees, ← prod_pow]
  rw [Tree.avg_twist_pi (fun i D w => U P θ (part E i) D w ^ 2)]
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    (prod_le_prod (s:=univ) (g:=fun _ => m)
      (fun i _ => Tree.avg_nonneg fun D => Tree.avg_nonneg fun w => sq_nonneg _)
      (fun i _ => h i))

lemma U_second (v : Valid (s :: ss)) (law : Law P (s :: ss)) (θ : F)
    (E : Finset (Node (s :: ss))) (hr : root (s :: ss) ∈ E) {m : ℝ}
    (h : ∀ (i : Branch s) (δ : F), (𝔼 D, 𝔼 w, U P δ (part E i) D w ^ 2) ≤ m) :
    (𝔼 D, 𝔼 w, U P θ E D w ^ 2) ≤ second s m := by
  trans 𝔼 x : Segment s, ((1-s.q)^2 * mismatch x ^ 2 +
      2 * (1-s.q) * s.q * mismatch x + s.q^2 * m^s.ar)
  · rw [expect_comm]
    refine Eq.trans_le (Tree.avg_prod
      (fun w : Segment s × (Branch s → Word ss) => 𝔼 D, U P θ E D w ^ 2)) ?_
    apply Tree.avg_le
    intro x
    rw [expect_comm, avg_draw]
    refine avg_bound fun a => ?_
    trans 𝔼 d, 𝔼 z, ((1-s.q) * mismatch x + s.q * subtrees P (inherit θ x) E d z)^2
    · exact le_of_eq (Tree.avg_congr fun d => Tree.avg_congr fun z =>
        congrArg (· ^ 2) (U_cons law θ E hr ((drawEquiv s ss t).symm (a,d)) (x,z)))
    simp only [add_sq, mul_pow, expect_add_distrib, Fintype.expect_const,
      ← mul_expect]
    have ha := subtrees_avg v.tail law.tail (inherit θ x) E
    have hb := subtrees_sq (P:=P) (inherit θ x) E fun i => h i _
    rw [ha]
    linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg s.q)]
  · simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect,
      expect_mismatch s v.head.len_pos, mismatch_sq s v.head.len_pos, second]
    exact le_of_eq (by ring)

private lemma contract_power {z c h d : ℝ} (hz : 0 ≤ z)
    (hh : 0 ≤ h) (hz' : z ≤ c^2) (hd : z ≤ h + d) (hd' : 0 ≤ d)
    (b : ℕ) : z^b - h^b ≤ d * b * (c^2)^(b-1) := by
  rcases le_total z h with he | he
  · exact (sub_nonpos.mpr (pow_le_pow_left₀ hz he _)).trans (by positivity)
  have he' := abs_pow_sub_pow_le z h b
  rw [abs_of_nonneg (sub_nonneg.mpr he), abs_of_nonneg hz, abs_of_nonneg hh,
      max_eq_left he] at he'
  refine ((le_abs_self _).trans he').trans ?_
  have hdiff : z - h ≤ d := by linarith
  gcongr

lemma steady_step (v : Valid (s :: ss)) (law : Law P (s :: ss)) (θ : F)
    (E : Finset (Node (s :: ss))) (hr : root (s :: ss) ∈ E) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ (i : Branch s) (δ : F),
      (𝔼 D, 𝔼 w, U P δ (part E i) D w ^ 2) ≤ moment ss + d) :
    (𝔼 D, 𝔼 w, U P θ E D w ^ 2) + 1/10000000 ≤ s.moment + d * (3/4) := by
  let z := min (price ss ^ 2) (moment ss + d)
  have hh : 0 ≤ moment ss := by linarith [v.tail.moment_min]
  have hz : 0 ≤ z := le_min (sq_nonneg _) (by positivity)
  have h1 := U_second v law θ E hr (m:=z)
    (fun i δ => le_min (U_sq v.tail law.tail δ _) (h i δ))
  have h2 := contract_power hz hh (min_le_left _ _) (min_le_right _ _) hd s.ar
  have h3 := v.head.steady
  unfold second at h1 h3
  linarith only [h1,h3, mul_le_mul_of_nonneg_left h2 (sq_nonneg s.q),
    mul_le_mul_of_nonneg_left v.head.contract hd]

lemma U_converges (v : Valid ss) (law : Law P ss) (θ : F)
    (E : Finset (Node ss)) (k : ℕ) (he : Early k E) :
    (𝔼 D, 𝔼 w, U P θ E D w ^ 2) ≤ moment ss + 9 * (3/4)^k := by
  induction k generalizing ss θ with
  | zero =>
    exact (U_sq v law θ E).trans (by nlinarith [v.price_min,v.price_max,v.moment_min])
  | succ k ih =>
    cases ss with
    | nil =>
      have hu : E = univ := by
        ext u
        cases u
        exact iff_of_true he.root_mem (mem_univ _)
      simp only [hu, U_univ, Fintype.expect_const, phi_nil law, moment]
      have h := Tree.final_sq θ
      unfold Tree.H at h
      have : (0:ℝ) ≤ (3/4)^(k+1) := by positivity
      exact h.trans (by linarith)
    | cons s ss =>
      have h := steady_step v law θ E he.root_mem (d:=9*(3/4)^k) (by positivity)
        (fun i δ => ih v.tail law.tail δ _ (he.part i))
      rw [moment, pow_succ]
      linarith

lemma U_steady (v : Valid ss) (law : Law P ss) (θ : F) (E : Finset (Node ss))
    (he : Early 70 E) :
    (𝔼 D, 𝔼 w, U P θ E D w ^ 2) ≤ moment ss := by
  cases ss with
  | nil =>
    have hu : E = univ := by
      ext u
      cases u
      exact iff_of_true (he _ (by decide)) (mem_univ _)
    simp only [hu, U_univ, Fintype.expect_const, phi_nil law, moment]
    exact (Tree.final_sq θ).trans (by norm_num [Tree.H])
  | cons s ss =>
    have he' : Early (69+1) E := he
    have h := steady_step v law θ E he'.root_mem (d:=9*(3/4)^69) (by positivity)
      (fun i δ => U_converges v.tail law.tail δ _ _ (he'.part i))
    rw [moment]
    linarith only [h, show (9:ℝ)*(3/4)^69*(3/4) ≤ 1/10000000 by norm_num]

lemma phi_sq (v : Valid ss) (law : Law P ss) (θ : F) :
    (𝔼 w : Word ss, phi P θ w ^ 2) ≤ moment ss := by
  simpa only [U_univ, Fintype.expect_const] using U_steady v law θ univ (fun _ _ => mem_univ _)

end Staged

end

end Part

/- Staged.Schedule -/
section Part

/-!
# A schedule of constant stages

All repeat counts are multiplied by one common integer. A stage is
followed by a unary reset. With a fixed list of stages the extra edges
from resets affect constants only.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

structure Stage where
  step : Step
  copies : ℕ

abbrev Schedule := List Stage

def Stage.run (d : Stage) (n : ℕ) : Seq :=
  List.replicate (d.copies * n) d.step ++ [reset]

def runs (ds : Schedule) (n : ℕ) : Seq :=
  ds.flatMap fun d => d.run n

/-- Edges per repeat, omitting the fixed resets. -/
def lengthRate : Schedule → ℕ
  | [] => 0
  | d :: ds => d.step.len * d.copies + lengthRate ds

/-- Branch factor per repeat. -/
def growth : Schedule → ℕ
  | [] => 1
  | d :: ds => d.step.ar ^ d.copies * growth ds

def ratio (ds : Schedule) : ℝ := (growth ds : ℝ) / 2 ^ lengthRate ds

/-- No moment inequalities are required to read these rate conditions.
The first strict bound is stronger than 0.2505. -/
structure Rates (ds : Schedule) : Prop where
  pos : 0 < lengthRate ds
  gain : ((2 : ℕ) ^ lengthRate ds) ^ 251 < growth ds ^ 1000
  room : growth ds ^ 3 ≤ 2 ^ lengthRate ds

def Ordinary (s : Step) : Prop := Regular s s.price s.moment

def Legal (ds : Schedule) : Prop :=
  ∀ d ∈ ds, Ordinary d.step

variable {s : Step} {ss : Seq} {ds : Schedule}

lemma Regular.mono {c h c' h' : ℝ} (v : Regular s c h)
    (hc : 0 ≤ c') (hle : c' ≤ c) (hh : 0 ≤ h') (he : h' ≤ h) :
    Regular s c' h' := by
  have hc' := hc.trans hle
  have hq := v.q_pos
  refine { v with budget := ?_, steady := ?_, contract := ?_, decay := ?_ }
  · refine lt_of_le_of_lt ?_ v.budget
    gcongr
  · refine le_trans ?_ v.steady
    unfold second
    gcongr
  · refine le_trans ?_ v.contract
    gcongr
  · refine le_trans ?_ v.decay
    gcongr

lemma valid_reset (v : Valid ss) : Valid (reset :: ss) :=
  ⟨reset_regular v.price_max v.moment_max, v⟩

lemma valid_repeat (o : Ordinary s) (n : ℕ) (v : Valid ss) :
    Valid (List.replicate n s ++ reset :: ss) := by
  induction n with
  | zero => exact valid_reset v
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    refine ⟨o.mono (by linarith [ih.price_min]) ?_ (by linarith [ih.moment_min]) ?_, ih⟩
    · cases n with
      | zero => exact o.price_min
      | succ _ => simp [List.replicate_succ, price]
    · cases n with
      | zero => exact o.moment_min
      | succ _ => simp [List.replicate_succ, moment]

@[simp] theorem runs_nil (n : ℕ) : runs [] n = [] := rfl
@[simp] theorem runs_cons (d : Stage) (ds : Schedule) (n : ℕ) :
    runs (d :: ds) n = d.run n ++ runs ds n := by simp [runs]

lemma Legal.valid (v : Legal ds) (n : ℕ) : Valid (runs ds n) := by
  induction ds with
  | nil => exact trivial
  | cons d ds ih =>
    rw [runs_cons, Stage.run, List.append_assoc, List.singleton_append]
    exact valid_repeat (v d (by simp)) _ (ih fun d hd => v d (by simp [hd]))

lemma span_append (l r : Seq) : span (l ++ r) = span l + span r := by
  induction l with
  | nil => simp [span]
  | cons s l ih => simp [span, ih, add_assoc]

lemma leaves_append (l r : Seq) : leaves (l ++ r) = leaves l * leaves r := by
  induction l with
  | nil => simp [leaves]
  | cons s l ih => simp [leaves, ih, mul_assoc]

lemma span_replicate (s : Step) (n : ℕ) : span (List.replicate n s) = s.len * n := by
  induction n with
  | zero => simp [span]
  | succ n ih => rw [List.replicate_succ, span, ih, Nat.mul_succ, add_comm]

lemma leaves_replicate (s : Step) (n : ℕ) : leaves (List.replicate n s) = s.ar ^ n := by
  induction n with
  | zero => simp [leaves]
  | succ n ih => rw [List.replicate_succ, leaves, ih, pow_succ']

lemma span_runs (ds : Schedule) (n : ℕ) :
    span (runs ds n) = lengthRate ds * n + 64 * ds.length := by
  induction ds with
  | nil => simp [span, lengthRate]
  | cons d ds ih =>
    rw [runs_cons, span_append, Stage.run, span_append, span_replicate, ih]
    simp only [lengthRate, List.length_cons, span, reset]
    ring

lemma leaves_runs (ds : Schedule) (n : ℕ) :
    leaves (runs ds n) = growth ds ^ n := by
  induction ds with
  | nil => simp [leaves, growth]
  | cons d ds ih =>
    rw [runs_cons, leaves_append, Stage.run, leaves_append, leaves_replicate, ih]
    simp [leaves, growth, reset, mul_pow, pow_mul]

end Staged

end

end Part

/- Staged.Inverse -/
section Part

/-!
# Inverse moments on sets of words

A word is closed at depth k if there is no all-zero path through
its first k segments. At depth zero the set is empty. One level past
the last segment the set contains all words. Only the case of a zero
segment depends on the cutoff at the children.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

variable {s : Step} {ss : Seq} {t : ℕ} {P : Plan t}

def Closed : {ss : Seq} → ℕ → Word ss → Prop
  | _, 0, _ => False
  | [], _+1, _ => True
  | s :: ss, k+1, w => w.1 ≠ 0 ∨ ∀ i : Branch s, Closed (ss:=ss) k (w.2 i)

lemma closed_mono {l k : ℕ} (h : l ≤ k) (w : Word ss) : Closed l w → Closed k w := by
  induction ss generalizing l k with
  | nil => cases l <;> cases k <;> simp [Closed]; omega
  | cons s ss ih =>
    cases l with
    | zero => simp [Closed]
    | succ l =>
      cases k with
      | zero => omega
      | succ k =>
        rw [Closed, Closed]
        exact Or.imp_right fun h' i => ih (Nat.le_of_succ_le_succ h) _ (h' i)

lemma closed_all (w : Word ss) : Closed (ss.length+1) w := by
  induction ss with
  | nil => trivial
  | cons s ss ih => exact Or.inr fun i => ih (w.2 i)

def restricted (P : Plan t) (ν : ℝ) (k : ℕ) (w : Word ss) : ℝ :=
  if Closed k w then (phi P 1 w)^(-ν) else 0

def invMoment (P : Plan t) (ss : Seq) (ν : ℝ) (k : ℕ) : ℝ :=
  𝔼 w : Word ss, restricted P ν k w

@[simp] lemma invMoment_zero (P : Plan t) (ss : Seq) (ν : ℝ) : invMoment P ss ν 0 = 0 := by
  simp [invMoment,restricted,Closed]

lemma invMoment_nn (law : Law P ss) (ν : ℝ) (k : ℕ) : 0 ≤ invMoment P ss ν k := by
  refine Tree.avg_nonneg fun w => ?_
  unfold restricted; split
  · exact Real.rpow_nonneg (phi_nn law _ _) _
  · exact le_rfl

lemma invMoment_mono (law : Law P ss) (ν : ℝ) : Monotone (invMoment P ss ν) := by
  refine fun l k h => Tree.avg_le fun w => ?_
  unfold restricted
  by_cases hw : Closed l w
  · rw [if_pos hw,if_pos (closed_mono h w hw)]
  rw [if_neg hw]
  split
  · exact Real.rpow_nonneg (phi_nn law _ _) _
  · exact le_rfl

lemma invMoment_nil (law : Law P []) {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    invMoment P [] ν k ≤ (64 : ℝ)^ν := by
  apply avg_bound
  intro w
  rw [restricted, phi_nil law]
  split
  · calc
      _ ≤ ((64:ℝ)⁻¹)^(-ν) := Real.rpow_le_rpow_of_nonpos (by norm_num)
        (by linarith [Tree.final_min w]) (by linarith)
      _ = _ := by rw [Real.inv_rpow (by norm_num : (0:ℝ) ≤ 64),Real.rpow_neg (by norm_num),inv_inv]
  · positivity

/-- Linear coefficient of the difference estimate at the fixed point. -/
def factor (s : Step) (ν A : ℝ) : ℝ :=
  s.ar * s.q^(-ν) * A^(s.ar - 1) / 2^s.len

/-- Upper bound on the contribution of nonzero segments, before division
by the number of segments. The two values of the subtree product are
zero and the indicated bound on its second moment. -/
def off (s : Step) (ν : ℝ) : ℝ :=
  let m := s.moment ^ s.ar
  ∑ i ∈ range s.len, (s.len.choose (i+1) : ℝ) *
    ((1 - 1/m) * ((1-s.q) * (2 * ((i:ℝ)+1) / s.len))^(-ν) +
       (1/m) * ((1-s.q) * (2 * ((i:ℝ)+1) / s.len) + s.q*m)^(-ν))

structure Fixed (s : Step) (ν A : ℝ) : Prop where
  lower : (1.03 : ℝ)^ν ≤ A
  upper : A ≤ (64 : ℝ)^ν
  self : (off s ν + s.q^(-ν) * A^s.ar) / 2^s.len ≤ A

lemma Fixed.pos {ν A : ℝ} (h : Fixed s ν A) : 0 < A :=
  lt_of_lt_of_le (by positivity) h.lower

def nonzeroMoment (P : Plan t) (s : Step) (ss : Seq) (ν : ℝ) : ℝ :=
  𝔼 x : Segment s, if x = 0 then 0 else
    𝔼 z : Branch s → Word ss, (phi P 1 (ss:=s::ss) (x,z))^(-ν)

lemma rpow_prod {A : Type} (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) (I : Finset A) (ν : ℝ) :
    (∏ i ∈ I, f i)^ν = ∏ i ∈ I, f i ^ν := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert j I hj ih =>
    rw [prod_insert hj, prod_insert hj, Real.mul_rpow (hf _) (prod_nonneg fun i _ => hf _), ih]

lemma restricted_zero (v : Valid (s :: ss)) (law : Law P (s :: ss)) (ν : ℝ) (k : ℕ)
    (z : Branch s → Word ss) :
    restricted P ν (k+1) (ss:=s::ss) (0,z) = s.q^(-ν) * ∏ i, restricted P ν k (z i) := by
  simp only [restricted, Closed, ne_eq, not_true_eq_false, false_or, prod_ite_zero, mem_univ,
    forall_const]
  rw [phi_cons law 1 (0,z)]
  simp only [inherit, Pi.zero_apply, sum_const_zero, sub_zero, mismatch_zero, mul_zero, zero_add]
  rw [Real.mul_rpow v.head.q_pos.le (prod_nonneg fun i _ => phi_nn law.tail _ _),
    rpow_prod _ (fun i => phi_nn law.tail _ _) _ _]
  split <;> simp

lemma invMoment_step (v : Valid (s :: ss)) (law : Law P (s :: ss)) (ν : ℝ) (k : ℕ) :
    invMoment P (s :: ss) ν (k+1) = nonzeroMoment P s ss ν +
      s.q^(-ν) * invMoment P ss ν k ^ s.ar / 2 ^ s.len := by
  rw [invMoment]
  refine Eq.trans (Tree.avg_prod
    (fun w : Segment s × (Branch s → Word ss) => restricted P ν (k+1) (ss:=s::ss) w)) ?_
  let y := s.q^(-ν) * invMoment P ss ν k ^ s.ar
  have e : y / (2 : ℝ)^s.len =
      𝔼 x : Segment s, if x = 0 then y else 0 := by
    rw [Fintype.expect_eq_sum_div_card,card_bits]
    simp
  rw [show s.q ^ (-ν) * invMoment P ss ν k ^ s.ar = y by rfl, e, nonzeroMoment,
    ← expect_add_distrib]
  apply Tree.avg_congr
  intro x
  by_cases hx : x = 0
  · subst x
    simp only [ite_true, zero_add, restricted_zero v law, ← mul_expect,
      Tree.avg_pi (fun (_ : Branch s) w => restricted P ν k (ss:=ss) w),
      prod_const, card_univ, Fintype.card_fin]
    rfl
  · simp [restricted,Closed,hx]

lemma invMoment_delta (v : Valid (s :: ss)) (law : Law P (s :: ss)) (ν : ℝ)
    {k l : ℕ} (hkl : k ≤ l) {A : ℝ} (hA : invMoment P ss ν l ≤ A) :
    invMoment P (s :: ss) ν (l+1) - invMoment P (s :: ss) ν (k+1) ≤
      factor s ν A * (invMoment P ss ν l - invMoment P ss ν k) := by
  have h := abs_pow_sub_pow_le (invMoment P ss ν l) (invMoment P ss ν k) s.ar
  have he := invMoment_mono law.tail ν hkl
  rw [abs_of_nonneg (sub_nonneg.mpr he), abs_of_nonneg (invMoment_nn law.tail _ _),
    abs_of_nonneg (invMoment_nn law.tail _ _), max_eq_left he] at h
  have h' := (le_abs_self _).trans h
  have h'' := h'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (invMoment_nn law.tail _ _) hA _)
    (mul_nonneg (sub_nonneg.mpr he) (Nat.cast_nonneg _)))
  rw [invMoment_step v law, invMoment_step v law, add_sub_add_left_eq_sub, factor]
  convert mul_le_mul_of_nonneg_left h''
    (div_nonneg (Real.rpow_nonneg v.head.q_pos.le (-ν)) (by positivity : 0 ≤ (2:ℝ)^s.len)) using 1
    <;> first | rfl | ring

end Staged

end

end Part

/- Staged.Certificate -/
section Part

/-!
# What the finite certificate must prove

A column ends at one stage. It contains a fixed point at its final
stage and bounds the propagation of errors through every earlier
stage at the same inverse exponent. The product bound is for one
repeat. The schedule can then be repeated any number of times.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

inductive Column (ν : ℝ) : Schedule → ℝ → Prop
  | nil : Column ν [] 1
  | cons {ds : Schedule} {d : Stage} {A F r : ℝ} (ha : Fixed d.step ν A)
      (hf : factor d.step ν A ≤ F) (hr : Column ν ds r) :
      Column ν (d :: ds) (F ^ d.copies * r)

def Certificate (ds : Schedule) : Prop :=
  ∀ (pre : Schedule) (d : Stage) (rest : Schedule), ds = pre ++ d :: rest →
    ∃ ν A r : ℝ, ν ∈ Set.Icc (1/128 : ℝ) 1 ∧ Fixed d.step ν A ∧
      Column ν pre r ∧ r ≤ (ratio ds) ^ (1-ν)

lemma factor_nn {s : Step} (o : Ordinary s) (ν : ℝ) {A : ℝ}
    (h : 0 ≤ A) : 0 ≤ factor s ν A := by
  have := o.q_pos
  unfold factor
  positivity

lemma Column.nonneg {ds : Schedule} {ν r : ℝ} (hc : Column ν ds r)
    (hl : Legal ds) : 0 ≤ r := by
  induction hc with
  | nil => norm_num
  | @cons ds d A F r ha hf _ ih =>
    have hF := (factor_nn (hl d (by simp)) ν ha.pos.le).trans hf
    have hr := ih fun d hd => hl d (by simp [hd])
    positivity

end Staged

end

end Part

/- Staged.Data -/
section Part

/-!
# Rational stage data

The integers in each row encode segment length, arity, split probability
(in units of 10⁻⁸), price (10⁻⁵), second moment (10⁻⁷), and repeat count.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

structure Row where
  len : ℕ
  ar : ℕ
  q : ℕ
  c : ℕ
  h : ℕ
  copies : ℕ
  deriving Inhabited

def Row.toStage (x : Row) : Stage :=
  ⟨⟨x.len, x.ar, x.q / (100000000:ℝ), x.c / (100000:ℝ), x.h / (10000000:ℝ)⟩, x.copies⟩

def rows : List Row := [
  ⟨15, 9, 142174, 172432, 10664799, 39⟩,
  ⟨14, 8, 216848, 178458, 10711236, 29⟩,
  ⟨15, 10, 130595, 161935, 10664952, 19⟩,
  ⟨14, 9, 197514, 165489, 10711511, 17⟩,
  ⟨13, 8, 301228, 170273, 10764687, 18⟩,
  ⟨13, 9, 273670, 158879, 10765107, 12⟩,
  ⟨12, 8, 417244, 162529, 10826559, 15⟩,
  ⟨10, 6, 1004790, 175370, 10980776, 23⟩,
  ⟨8, 5, 2207357, 173496, 11199147, 20⟩,
  ⟨5, 3, 8500920, 198019, 11718451, 14⟩,
  ⟨6, 4, 4245320, 180583, 11542134, 18⟩,
  ⟨4, 3, 8927173, 193234, 12136340, 18⟩,
  ⟨5, 5, 2241362, 172834, 11918418, 5⟩,
  ⟨2, 2, 22928724, 218067, 13386345, 8⟩,
  ⟨3, 3, 8927173, 193234, 12854338, 5⟩,
  ⟨4, 5, 2241362, 172834, 12398896, 4⟩,
  ⟨4, 6, 1261017, 167581, 12441665, 3⟩,
  ⟨2, 3, 8927173, 193234, 14300514, 3⟩]

def schedule : Schedule := rows.map Row.toStage

end Staged

end

end Part

/- Staged.Integer -/
section Part

/-!
# Integer tests for fractional powers

The certificate uses exponents j/128. Nonnegative quantities can be
compared after raising both sides to the power 128. All remaining
inequalities are inequalities between natural numbers.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

def expo (j : ℕ) : ℝ := (j:ℝ) / 128

lemma expo_pow (x : ℝ) (hx : 0 ≤ x) (j : ℕ) :
    (x ^ expo j) ^ 128 = x ^ j := by
  rw [← Real.rpow_mul_natCast hx,expo,show (j:ℝ) / 128 * (↑(128:ℕ) : ℝ) = j by
    push_cast; ring, Real.rpow_natCast]

lemma power_bound {a b c d j : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : a^j*d^128 ≤ c^128*b^j) :
    ((a:ℝ) / b)^expo j ≤ (c:ℝ) / d := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  apply le_of_pow_le_pow_left₀ (n:=128) (by decide) (by positivity)
  rw [expo_pow _ (by positivity),div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

lemma powered_bound {a b c d j : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : a^128*d^j ≤ c^j*b^128) :
    (a:ℝ) / b ≤ ((c:ℝ) / d)^expo j := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  apply le_of_pow_le_pow_left₀ (n:=128) (by decide) (by positivity)
  rw [expo_pow _ (by positivity),div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

structure Cell where
  level : ℕ
  split : ℕ
  fee : ℕ
  rise : ℕ
  powers : List (ℕ × ℕ)
  deriving Inhabited

def Cell.A (e : Cell) : ℝ := e.level / (100000000:ℝ)
def Cell.Q (e : Cell) : ℝ := e.split / (10000000000:ℝ)
def Cell.Z (e : Cell) : ℝ := e.fee / (10000000000:ℝ)
def Cell.M (e : Cell) : ℝ := e.rise / (10000000000:ℝ)

def fitting (x : Row) (j : ℕ) (e : Cell) : Bool :=
  103^j * 100000000^128 ≤ e.level^128 * 100^j &&
  e.level^128 * 1^j ≤ 64^j * 100000000^128 &&
  100000000^j * 10000000000^128 ≤ e.split^128 * x.q^j &&
  (e.fee * 100000000^x.ar + e.split * e.level^x.ar) * 100000000 ≤
    e.level * 2^x.len * 10000000000 * 100000000^x.ar &&
  x.ar * e.split * e.level^(x.ar-1) ≤ e.rise * 2^x.len * 100000000^(x.ar-1)

private lemma check_self {x : Row} {e : Cell}
    (h : (e.fee * 100000000^x.ar + e.split * e.level^x.ar) * 100000000 ≤
      e.level * 2^x.len * 10000000000 * 100000000^x.ar) :
    (e.Z + e.Q * e.A^x.ar) / 2^x.len ≤ e.A := by
  have he := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at he
  rw [Cell.Z,Cell.A,Cell.Q,div_pow]
  field_simp
  linarith only [he]

private lemma check_rise {x : Row} {e : Cell}
    (h : x.ar * e.split * e.level^(x.ar-1) ≤ e.rise * 2^x.len * 100000000^(x.ar-1)) :
    x.ar * e.Q * e.A^(x.ar-1) / 2^x.len ≤ e.M := by
  have he := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at he
  rw [Cell.M,Cell.A,Cell.Q,div_pow]
  field_simp
  linarith only [he]

lemma fitting_sound {x : Row} {j : ℕ} {e : Cell} (o : Ordinary x.toStage.step)
    (h : fitting x j e = true) (hz : off x.toStage.step (expo j) ≤ e.Z) :
    Fixed x.toStage.step (expo j) e.A ∧ factor x.toStage.step (expo j) e.A ≤ e.M := by
  simp only [fitting,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hq⟩,hs⟩,hf⟩ := h
  have hx : 0 < x.q := by
    have := o.q_pos
    change 0 < (x.q:ℝ)/100000000 at this
    exact_mod_cast (show (0:ℝ) < x.q by linarith)
  have he : x.toStage.step.q ^ (-expo j) ≤ e.Q := by
    change ((x.q:ℝ)/100000000) ^ (-expo j) ≤ e.Q
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),inv_div]
    exact power_bound hx (by decide) hq
  have hn : 0 ≤ e.A := by unfold Cell.A; positivity
  have hl : (1.03 : ℝ)^expo j ≤ e.A := by
    rw [show (1.03 : ℝ) = (103:ℕ)/(100:ℕ) by norm_num]
    exact power_bound (by decide) (by decide) ha
  have hu : e.A ≤ (64:ℝ)^expo j := by
    simpa only [Cell.A,Nat.cast_one,div_one,Nat.cast_ofNat] using
      powered_bound (by decide : 0 < 100000000) (by decide : 0 < 1) hb
  constructor
  · refine ⟨hl,hu,?_⟩
    exact le_trans (div_le_div_of_nonneg_right
      (add_le_add hz (mul_le_mul_of_nonneg_right he (pow_nonneg hn _))) (by positivity))
      (check_self hs)
  · unfold factor
    exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
        (pow_nonneg hn _)) (by positivity)) (check_rise hf)

end Staged

end

end Part

/- Staged.CheckOff -/
section Part

/-!
# An integer certificate for the contribution of nonzero segments

At each nonzero mismatch count the certificate gives two integer upper
bounds in units of 10⁻¹⁰. Raising to the power 128 checks them by integer
multiplication. Both weights use the same denominator throughout a row,
so the final check needs only one rounding for the whole sum.
-/

namespace Staged
open Finset

namespace OffCheck

def scale : ℕ := 10000000000

/-- The subtree moment bound is M/D. -/
def M (x : Row) := x.h ^ x.ar
def D (x : Row) := 10000000 ^ x.ar

/-- The two bases are a/d and b/(d D). -/
def d (x : Row) := 100000000 * x.len
def a (x : Row) (i : ℕ) := (100000000 - x.q) * (2*(i+1))
def b (x : Row) (i : ℕ) := a x i * D x + x.q * M x * x.len

def power (n d j p : ℕ) : Bool :=
  Nat.ble (d^j * scale^128) (n^j * p^128)

def valid (x : Row) (j i : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (u,v) :: ps => power (a x i) (d x) j u &&
      power (b x i) (d x * D x) j v && valid x j (i+1) ps

def binom (n k : ℕ) := n.descFactorial k / k.factorial

def total (x : Row) (i : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (u,v) :: ps =>
    binom x.len (i+1) * ((M x - D x)*u + D x*v) + total x (i+1) ps

end OffCheck
open OffCheck

def checkOff (x : Row) (j : ℕ) (ps : List (ℕ × ℕ)) (z : ℕ) : Bool :=
  Nat.beq ps.length x.len && valid x j 0 ps && Nat.ble (total x 0 ps) (M x*z)

namespace OffCheck
open Real

lemma power_sound {n d j p : ℕ} (hn : 0 < n) (hd : 0 < d) (hp : power n d j p = true) :
    ((n:ℝ)/d)^(-((j:ℝ)/128)) ≤ (p:ℝ)/scale := by
  have hs : 0 < scale := by decide
  rw [power, Nat.ble_eq] at hp
  apply le_of_pow_le_pow_left₀ (by decide : 128 ≠ (0:ℕ)) (by positivity)
  have he : -((j:ℝ)/128) * ((128:ℕ):ℝ) = -(j:ℝ) := by push_cast; ring
  rw [← rpow_mul_natCast (by positivity), he, rpow_neg (by positivity), rpow_natCast,
    div_pow, div_pow, inv_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [Nat.cast_mul, Nat.cast_pow, mul_comm] using
    (Nat.cast_le (α := ℝ)).mpr hp

variable {x : Row}

lemma q_lt (o : Ordinary x.toStage.step) : x.q < 100000000 := by
  have h : (x.q:ℝ)/100000000 ≤ 1/4 := o.q_le
  exact_mod_cast (show (x.q:ℝ) < 100000000 by linarith)

lemma D_pos (x : Row) : 0 < D x := pow_pos (by decide) _

lemma D_le (o : Ordinary x.toStage.step) : D x ≤ M x := by
  have h : 1.03 ≤ (x.h:ℝ)/10000000 := o.moment_min
  have h' : (10000000:ℕ) ≤ x.h := by
    exact_mod_cast (show (10000000:ℝ) ≤ x.h by linarith)
  exact Nat.pow_le_pow_left h' _

lemma d_pos (o : Ordinary x.toStage.step) : 0 < d x :=
  Nat.mul_pos (by decide) o.len_pos

lemma a_pos (o : Ordinary x.toStage.step) (i : ℕ) : 0 < a x i :=
  Nat.mul_pos (Nat.sub_pos_of_lt (q_lt o)) (by positivity)

lemma b_pos (o : Ordinary x.toStage.step) (i : ℕ) : 0 < b x i :=
  Nat.add_pos_left (Nat.mul_pos (a_pos o i) (D_pos _)) _

lemma moment (x : Row) :
    x.toStage.step.moment ^ x.toStage.step.ar = (M x:ℝ)/D x := by
  simp only [Row.toStage, M, D, Nat.cast_pow, Nat.cast_ofNat, div_pow]

lemma base₁ (o : Ordinary x.toStage.step) (i : ℕ) :
    (1-x.toStage.step.q) * (2*((i:ℝ)+1)/x.toStage.step.len) = (a x i:ℝ)/d x := by
  simp only [Row.toStage, a, d, Nat.cast_mul, Nat.cast_sub (q_lt o).le, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_one]
  ring

lemma base₂ (x : Row) (i : ℕ) (h : 0 < x.len) :
    (a x i:ℝ)/d x + x.toStage.step.q*((M x:ℝ)/D x) = (b x i:ℝ)/(d x * D x : ℕ) := by
  have := D_pos x
  simp only [Row.toStage, b, d, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

lemma weighted {y z : ℝ} {u v : ℕ} (o : Ordinary x.toStage.step)
    (hy : y ≤ (u:ℝ)/scale) (hz : z ≤ (v:ℝ)/scale) :
    (1-1/((M x:ℝ)/D x))*y + (1/((M x:ℝ)/D x))*z ≤
      (((M x - D x)*u + D x*v : ℕ) : ℝ) / ((M x:ℝ)*scale) := by
  have hD := D_pos x
  have hM := hD.trans_le (D_le o)
  have hs : 0 < scale := by decide
  have hm : 1 ≤ (M x:ℝ)/D x :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast D_le o)
  have hn := sub_nonneg.mpr (div_le_one_of_le₀ hm (by positivity))
  refine (add_le_add (mul_le_mul_of_nonneg_left hy hn)
    (mul_le_mul_of_nonneg_left hz (by positivity))).trans_eq ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (D_le o)]
  field_simp

noncomputable def summand (s : Step) (j i : ℕ) : ℝ :=
  let m := s.moment ^ s.ar
  let y := (1-s.q) * (2*((i:ℝ)+1)/s.len)
  (s.len.choose (i+1) : ℝ) *
    ((1-1/m) * y^(-((j:ℝ)/128)) + (1/m) * (y+s.q*m)^(-((j:ℝ)/128)))

lemma term {j i u v : ℕ} (o : Ordinary x.toStage.step)
    (hu : power (a x i) (d x) j u = true)
    (hv : power (b x i) (d x * D x) j v = true) :
    summand x.toStage.step j i ≤
      ((binom x.len (i+1) * ((M x - D x)*u + D x*v) : ℕ) : ℝ) / ((M x:ℝ)*scale) := by
  dsimp only [summand]
  conv_rhs => rw [Nat.cast_mul, mul_div_assoc]
  rw [base₁ o, moment, base₂ x i o.len_pos,
    binom, ← Nat.choose_eq_descFactorial_div_factorial]
  exact mul_le_mul_of_nonneg_left
    (weighted o (power_sound (a_pos o i) (d_pos o) hu)
      (power_sound (b_pos o i) (Nat.mul_pos (d_pos o) (D_pos x)) hv))
    (Nat.cast_nonneg _)

lemma sum_bound {j i : ℕ} {ps : List (ℕ × ℕ)} (o : Ordinary x.toStage.step)
    (h : valid x j i ps = true) :
    (∑ k ∈ range ps.length, summand x.toStage.step j (i+k)) ≤
      (total x i ps:ℝ) / ((M x:ℝ)*scale) := by
  induction ps generalizing i with
  | nil => simp [total]
  | cons uv ps ih =>
    rcases uv with ⟨u,v⟩
    rw [valid, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [List.length_cons, sum_range_succ', total, Nat.cast_add, add_div, Nat.add_zero]
    rw [add_comm (∑ k ∈ range ps.length, summand x.toStage.step j (i+(k+1)))]
    refine add_le_add (term o h.1.1 h.1.2) ?_
    simpa only [Nat.add_assoc, Nat.add_comm 1] using ih h.2

end OffCheck

lemma checkOff_sound {x : Row} {j z : ℕ} {ps : List (ℕ × ℕ)}
    (o : Ordinary x.toStage.step) (_hj : 1 ≤ j) (_hj' : j ≤ 128)
    (hc : checkOff x j ps z = true) :
    off x.toStage.step ((j:ℝ)/128) ≤ (z:ℝ)/10000000000 := by
  -- The integer comparison itself works for every nonnegative numerator.
  rw [checkOff, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
  have hs := sum_bound o hc.1.2
  rw [hc.1.1] at hs
  simp only [Nat.zero_add] at hs
  have hM := (D_pos x).trans_le (D_le o)
  refine hs.trans ((div_le_div_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr hc.2) (by positivity)).trans_eq ?_)
  rw [Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]
  norm_num [OffCheck.scale]

end Staged

end Part

/- Staged.Check -/
section Part

/-!
# Checking one column

Each integer test has an implication over the reals. The product test
uses the global length and growth of the schedule. The last entry in a
column controls the inverse moment at that stage and contributes no
factor to the product.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

namespace Verify

def test (x : Row) (j : ℕ) (e : Cell) : Bool :=
  fitting x j e && checkOff x j e.powers e.fee

def pass (j : ℕ) (x : Row) : List Row → List Cell → Bool
  | [], [e] => test x j e
  | a::p, e::es => test a j e && pass j x p es
  | _, _ => false

def num : List Row → List Cell → ℕ
  | a::p, e::es => e.rise ^ a.copies * num p es
  | _, _ => 1

def den : List Row → ℕ
  | [] => 1
  | a::p => 10000000000 ^ a.copies * den p

def check (ds : Schedule) (p : List Row) (x : Row) (c : ℕ × List Cell) : Bool :=
  let j := c.1
  let es := c.2
  1 ≤ j && j ≤ 128 && pass j x p es &&
    num p es ^ 128 * (2 ^ lengthRate ds) ^ (128-j) ≤ growth ds ^ (128-j) * den p ^ 128

lemma den_pos (p : List Row) : 0 < den p := by
  induction p with
  | nil => exact Nat.one_pos
  | cons a p ih => rw [den]; positivity

variable {p : List Row} {x : Row} {es : List Cell} {j : ℕ}

lemma test_sound (o : Ordinary x.toStage.step) (hj : 1 ≤ j) (hu : j ≤ 128)
    {e : Cell} (h : test x j e = true) :
    Fixed x.toStage.step (expo j) e.A ∧ factor x.toStage.step (expo j) e.A ≤ e.M := by
  rw [test,Bool.and_eq_true] at h
  exact fitting_sound o h.1 (checkOff_sound o hj hu h.2)

lemma pass_sound (hj : 1 ≤ j) (hu : j ≤ 128) (o : Ordinary x.toStage.step)
    (hl : Legal (p.map Row.toStage)) (h : pass j x p es = true) :
    (∃ A, Fixed x.toStage.step (expo j) A) ∧
      Column (expo j) (p.map Row.toStage) ((num p es : ℝ) / den p) := by
  induction p generalizing es with
  | nil =>
    cases es with
    | nil => simp [pass] at h
    | cons e es =>
      cases es with
      | cons => simp [pass] at h
      | nil =>
        rw [pass] at h
        refine ⟨⟨_,(test_sound o hj hu h).1⟩,?_⟩
        simp only [num,den,Nat.cast_one,div_one,List.map_nil]
        exact .nil
  | cons a p ih =>
    cases es with
    | nil => simp [pass] at h
    | cons e es =>
      rw [pass,Bool.and_eq_true] at h
      have ha := test_sound (x:=a) (hl a.toStage (by simp)) hj hu h.1
      obtain ⟨h₁,h₂⟩ := ih (fun d hd => hl d (by simp [hd])) h.2
      refine ⟨h₁,?_⟩
      rw [num,den,List.map_cons,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,
        Nat.cast_ofNat, mul_div_mul_comm,← div_pow]
      exact .cons ha.1 ha.2 h₂

def Goal (ds : Schedule) (pre : Schedule) (d : Stage) : Prop :=
  ∃ ν A r : ℝ, ν ∈ Set.Icc (1/128 : ℝ) 1 ∧ Fixed d.step ν A ∧
      Column ν pre r ∧ r ≤ (ratio ds) ^ (1-ν)

lemma check_sound {ds : Schedule} {c : ℕ × List Cell}
    (o : Ordinary x.toStage.step) (hl : Legal (p.map Row.toStage))
    (h : check ds p x c = true) : Goal ds (p.map Row.toStage) x.toStage := by
  rcases c with ⟨j,es⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hj,hu⟩,hp⟩,he⟩ := h
  obtain ⟨⟨A,hA⟩,hc⟩ := pass_sound hj hu o hl hp
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hu' : (j:ℝ) ≤ 128 := by exact_mod_cast hu
  refine ⟨expo j,A,_,⟨by unfold expo; linarith, by unfold expo; linarith⟩,hA,hc,?_⟩
  have he' := powered_bound (den_pos p) (by positivity) he
  rw [show 1 - expo j = expo (128-j) by
        unfold expo; rw [Nat.cast_sub hu]; push_cast; ring]
  simpa only [ratio,Nat.cast_pow,Nat.cast_ofNat] using he'

/-- The suffix being traversed and all preceding rows are explicit. -/
def Visits (ds : Schedule) (p : List Row) : List Row → Prop
  | [] => True
  | x :: xs => (Ordinary x.toStage.step → Legal (p.map Row.toStage) →
      Goal ds (p.map Row.toStage) x.toStage) ∧ Visits ds (p++[x]) xs

lemma visits_sound {ds : Schedule} {xs : List Row} (h : Visits ds p xs)
    (l : Legal ds) (he : ds = p.map Row.toStage ++ xs.map Row.toStage) :
    ∀ pre d rest, xs.map Row.toStage = pre ++ d :: rest →
      Goal ds (p.map Row.toStage ++ pre) d := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    intro pre d rest he'
    rw [List.map_cons] at he'
    rw [Visits] at h
    cases pre with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at he'
      rw [← he'.1]
      rw [List.append_nil]
      exact h.1 (l _ (by rw [he]; simp)) (fun d hd => l d (by rw [he]; simp [hd]))
    | cons a pre =>
      simp only [List.cons_append,List.cons.injEq] at he'
      rw [← he'.1]
      simpa using ih h.2 (by simpa using he) pre d rest he'.2

theorem certificate_of_visits {xs : List Row} (hl : Legal (xs.map Row.toStage))
    (h : Visits (xs.map Row.toStage) [] xs) : Certificate (xs.map Row.toStage) := by
  intro pre d rest he
  exact visits_sound h hl rfl pre d rest he

def inspectAll (ds : Schedule) (p : List Row) : List Row → List (ℕ × List Cell) → Bool
  | [], [] => true
  | x::xs, c::cs => check ds p x c && inspectAll ds (p++[x]) xs cs
  | _, _ => false

lemma inspectAll_sound {ds : Schedule} {xs : List Row} {cs : List (ℕ × List Cell)}
    (h : inspectAll ds p xs cs = true) : Visits ds p xs := by
  induction xs generalizing p cs with
  | nil => trivial
  | cons x xs ih =>
    cases cs with
    | nil => simp [inspectAll] at h
    | cons c cs =>
      rw [inspectAll,Bool.and_eq_true] at h
      exact ⟨fun o hl => check_sound o hl h.1, ih h.2⟩

end Verify
end Staged

end

end Part

/- Staged.Witnesses -/
section Part

/-!
# Integer witnesses

Column i has a numerator j for the exponent j/128. Its entries give
a fixed point, an upper bound on the negative power of the split
probability, the binomial sum bound, a multiplier bound, and the two
upper bounds for every nonzero mismatch count. The proof checks each
of these numbers by inequalities in the natural numbers.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

def column0 : ℕ × List Cell := (128, [
  ⟨118476613, 7033634841814, 355873404926549, 7499519404,
    [(75106782317, 73702178844), (37553391159, 37198925788), (25035594106, 24877556704),
     (18776695580, 18687659030), (15021356464, 14964318979), (12517797053, 12478162606),
     (10729540331, 10700407969), (9388347790, 9366035752), (8345198036, 8327564115),
     (7510678232, 7496391737), (6827889302, 6816080240), (6258898527, 6248974204),
     (5777444794, 5768987535), (5364770166, 5357477175), (5007118822, 5000765240)]⟩])

def column1 : ℕ × List Cell := (126, [
  ⟨115426639, 6348814427804, 355137302593102, 5494568700,
    [(72777422382, 71437450516), (36784958276, 36443146026), (24679163468, 24525802638),
     (18592760105, 18505970100), (14926159280, 14870367174), (12473950970, 12435071507),
     (10717741710, 10689095467), (9397610994, 9375625503), (8368819471, 8351411659),
     (7544347249, 7530220728), (6868718931, 6857024714), (6304891695, 6295050529),
     (5827183339, 5818786456), (5417225133, 5409975823), (5061530249, 5055207915)]⟩,
  ⟨120591663, 4190077033850, 178837386684807, 7587750554,
    [(68048950823, 66328334790), (34394977657, 33954527570), (23075716702, 22877865792),
     (17384757204, 17272722642), (13956381603, 13884335455), (11663497391, 11613279063),
     (10021392001, 9984384988), (8787032399, 8758626511), (7825083192, 7802589547),
     (7054178317, 7035923156), (6422446707, 6407333729), (5895252276, 5882533385),
     (5448581435, 5437728659), (5065258903, 5055888967)]⟩])

def column2 : ℕ × List Cell := (124, [
  ⟨113722556, 5730670634060, 354412629082437, 4403225433,
    [(70520305159, 69242312998), (36032249383, 35702721628), (24327807318, 24179022167),
     (18410626452, 18326047623), (14831565404, 14777005234), (12430258466, 12392129214),
     (10705956062, 10677794924), (9406883338, 9385225073), (8392507769, 8375327496),
     (7578167198, 7564202378), (6909792714, 6898215144), (6351222842, 6341466594),
     (5877350087, 5869015251), (5470192987, 5462988913), (5116532956, 5110243301)]⟩,
  ⟨117158159, 3807145158939, 178437341658732, 5632189443,
    [(66008831645, 64365960066), (33727118422, 33302032840), (22771457581, 22579301354),
     (17232823074, 17123524821), (13882729259, 13812197982), (11635043787, 11585741453),
     (10021052089, 9984632654), (8805086382, 8777073224), (7855604583, 7833381129),
     (7093360723, 7075295166), (6467744899, 6452766628), (5944909035, 5932286383),
     (5501351866, 5490567744), (5120242278, 5110920838)]⟩,
  ⟨118743987, 6222231354180, 354421270565874, 8912527073,
    [(70512384428, 69260070694), (36028202296, 35705355607), (24325074856, 24179315406),
     (18408558599, 18325702376), (14829899546, 14776451607), (12428862318, 12391510820),
     (10704753586, 10677167122), (9405826772, 9384610622), (8391565135, 8374735657),
     (7577316030, 7563636408), (6909016617, 6897675530), (6350509482, 6340952543),
     (5876689952, 5868525407), (5469578583, 5462521712), (5115958275, 5109797149)]⟩])

def column3 : ℕ × List Cell := (121, [
  ⟨111988772, 4914447177482, 353346765565191, 3339358962,
    [(67265202305, 66075429780), (34931966495, 34620195622), (23810130000, 23668023394),
     (18140765825, 18059438484), (14690797435, 14638060227), (12365006496, 12327993666),
     (10688301887, 10660866507), (9420809011, 9399642859), (8428165994, 8411329726),
     (7629181601, 7615462600), (6971864374, 6960465188), (6421358709, 6411733190),
     (5953411164, 5945172581), (5550617416, 5543484166), (5200159738, 5193921845)]⟩,
  ⟨114494365, 3297354027462, 177849310870528, 4152641271,
    [(63062758538, 61530718628), (32749565791, 32346725534), (22322574341, 22138744482),
     (17007407928, 16902140988), (13772978890, 13704693909), (11592493477, 11544557421),
     (10020542241, 9985004166), (8832236930, 8804816165), (7901610027, 7879796490),
     (7152542781, 7134766666), (6536291939, 6521520727), (6020179526, 6007705987),
     (5581467354, 5570790636), (5203838446, 5194593816)]⟩,
  ⟨113708439, 5325380987717, 353355011569660, 5164580206,
    [(67257829957, 66091965282), (34928137909, 34622687943), (23807520381, 23668303491),
     (18138777575, 18059106491), (14689187306, 14637525074), (12363651276, 12327393355),
     (10687130436, 10660254864), (9419776479, 9399042353), (8427242257, 8410749723),
     (7628345433, 7614906580), (6971100249, 6959933877), (6420654920, 6411226017),
     (5952758663, 5944688385), (5550009062, 5543021551), (5199589794, 5193479358)]⟩,
  ⟨119388495, 3601680006174, 177857073962780, 8166341093,
    [(63051209894, 61555824979), (32743568383, 32350484384), (22318486421, 22139126939),
     (17004293371, 16901591576), (13770456653, 13703837695), (11590370551, 11543605007),
     (10018707185, 9984037397), (8830619488, 8803868978), (7900163010, 7878882852),
     (7151232940, 7133891602), (6535094952, 6520685103), (6019077054, 6006908725),
     (5580445223, 5570029791), (5202885470, 5193867110)]⟩])

def column4 : ℕ × List Cell := (118, [
  ⟨110736333, 4214479002984, 352305900273987, 2617324510,
    [(64160349716, 63053387900), (33865281910, 33570492396), (23303468464, 23167824054),
     (17874860781, 17796708000), (14551365510, 14500421691), (12300097062, 12264190052),
     (10670676823, 10643964928), (9434755299, 9414082795), (8463975725, 8447486716),
     (7680539420, 7667070196), (7034493633, 7023276982), (6492269079, 6482778374),
     (6030456577, 6022318141), (5632224269, 5625165489), (5285153351, 5278970598)]⟩,
  ⟨112755156, 2855825855993, 177275491708461, 3231146432,
    [(60248173091, 58820366090), (31800346715, 31418822322), (21882539729, 21706783551),
     (16784941340, 16683619346), (13664096157, 13598026569), (11550098778, 11503519788),
     (10020032420, 9985375692), (8859471198, 8832646797), (7947884897, 7926486877),
     (7212218613, 7194738054), (6605565460, 6591007401), (6096403042, 6084084431),
     (5662749553, 5652185667), (5288799456, 5279636638)]⟩,
  ⟨111738431, 4557799453293, 352313764018058, 3776838343,
    [(64153492002, 63068775862), (33861662254, 33572849226), (23300977697, 23168091434),
     (17872950245, 17796388948), (14549810203, 14499904713), (12298782379, 12263607654),
     (10669536298, 10643369395), (9433746875, 9413496277), (8463071061, 8446918661),
     (7679718493, 7666524286), (7033741758, 7022754168), (6491575159, 6482278295),
     (6029812017, 6021839822), (5631622275, 5624707695), (5284588453, 5278532015)]⟩,
  ⟨114768323, 3112581274711, 177282887541961, 5146589820,
    [(60237413406, 58843771366), (31794667510, 31422382819), (21878631739, 21707149249),
     (16781943727, 16683090482), (13661655894, 13597198082), (11548036052, 11502594287),
     (10018242948, 9984432856), (8857888990, 8831720173), (7946465489, 7925590611),
     (7210930587, 7193877512), (6604385776, 6590183810), (6095314289, 6083297051),
     (5661738246, 5651432844), (5287854932, 5278916346)]⟩,
  ⟨120296133, 2109324319991, 89296069277641, 7509397116,
    [(56313475678, 54535650502), (29723524538, 29246492661), (20453431292, 20233366970),
     (15688747682, 15561792024), (12771719160, 12688898963), (10795783062, 10737378166),
     (9365642525, 9322177909), (8280875422, 8247228508), (7428823147, 7401979539),
     (6741201875, 6719270579), (6174168125, 6155901991), (5698258168, 5682800878),
     (5292925791, 5279669580)]⟩])

def column5 : ℕ × List Cell := (113, [
  ⟨109201846, 3262315299384, 350625557523422, 1812000641,
    [(59300793602, 58320666185), (32159364818, 31891237191), (22482877684, 22357539518),
     (17440318799, 17367290210), (14321913569, 14273894085), (12192670986, 12158583664),
     (10641366279, 10615855154), (9458045007, 9438198666), (8523997037, 8508094083),
     (7766905220, 7753861200), (7140128464, 7129225427), (6612197418, 6602940687),
     (6161087685, 6153125047), (5770910633, 5763984321), (5429907619, 5423824533)]⟩,
  ⟨110738249, 2247373690726, 176350020174143, 2240933171,
    [(55833571952, 54565811231), (30279058684, 29931090048), (21168340128, 21005496707),
     (16420611520, 16325676746), (13484534408, 13422089412), (11479785200, 11435447647),
     (10019182775, 9985994932), (8905048387, 8879226805), (8025612694, 8004919790),
     (7312786812, 7295812661), (6722656681, 6708467702), (6225592912, 6213545775),
     (5800858836, 5790495437), (5433494806, 5424479850)]⟩,
  ⟨109718320, 3516382360636, 350632812406936, 2472626388,
    [(59294723856, 58334295980), (32156073139, 31893381255), (22480576444, 22357786613),
     (17438533692, 17366992049), (14320447646, 14273406747), (12191423002, 12158030746),
     (10640277079, 10615286361), (9457076926, 9437635561), (8523124561, 8507546194),
     (7766110236, 7753332503), (7139397634, 7128717212), (6611520625, 6602452920),
     (6160457065, 6152657046), (5770319950, 5763535106), (5429351839, 5423393009)]⟩,
  ⟨111659313, 2440506635305, 176356832211973, 3239382075,
    [(55824023143, 54586603383), (30273880277, 29934338217), (21164719861, 21005835595),
     (16417803222, 16325181158), (13482228246, 13421306293), (11477821897, 11434566606),
     (10017469267, 9985091988), (8903525421, 8878334764), (8024240132, 8004053006),
     (7311536160, 7294977003), (6721506954, 6707664952), (6224528194, 6212775711),
     (5799866758, 5789756869), (5432565555, 5423771154)]⟩,
  ⟨114398171, 1681367734923, 88782594890663, 4210137886,
    [(52336747010, 50753409495), (28382698413, 27946337654), (19842578993, 19638086498),
     (15392197934, 15272899287), (12640005666, 12561501918), (10760812765, 10705057423),
     (9391687041, 9349944287), (8347330257, 8314847682), (7522973123, 7496939171),
     (6854791122, 6833433761), (6301620507, 6283766154), (5835687559, 5820527367),
     (5437554338, 5424512262)]⟩,
  ⟨119411368, 1829986430421, 88788094202734, 8311240032,
    [(52323979092, 50774661839), (28375774254, 27948937714), (19837738256, 19637732810),
     (15388442899, 15271768917), (12636922048, 12560148209), (10758187589, 10703662185),
     (9389395872, 9348574649), (8345293867, 8313528801), (7521137841, 7495679211),
     (6853118848, 6832233629), (6300083182, 6282623647), (5834263902, 5819439033),
     (5436227808, 5423474265)]⟩])

def column6 : ℕ × List Cell := (110, [
  ⟨108481844, 2797661432473, 349649362497532, 1473819170,
    [(56563565195, 55653298054), (31177344561, 30924277474), (22004459072, 21885035908),
     (17184680819, 17114629168), (14185982760, 14139679725), (12128666218, 12095656832),
     (10623818612, 10599024935), (9472046418, 9452697832), (8560213936, 8544667024),
     (7819190161, 7806406680), (7204269263, 7193560127), (6685215199, 6676104545),
     (6240820721, 6232969033), (5855756303, 5848914638), (5518656329, 5512637866)]⟩,
  ⟨109822383, 1946441856289, 175812875107003, 1831249523,
    [(53341635938, 52162254305), (29401445212, 29072482132), (20751058403, 20595647183),
     (16205820563, 16114608001), (13377931981, 13317621659), (11437802684, 11394797868),
     (10018673022, 9986366494), (8932507169, 8907292637), (8072613771, 8052351574),
     (7373799609, 7357137724), (6793905350, 6779946292), (6304417236, 6292541146),
     (5885336005, 5875100584), (5522205324, 5513286231)]⟩,
  ⟨108852457, 3009543474512, 349656268354527, 1970583369,
    [(56557929317, 55665959131), (31174238114, 30926301330), (22002266592, 21885271359),
     (17182968572, 17114343145), (14184569297, 14139209785), (12127457743, 12095121379),
     (10622760076, 10598472120), (9471102642, 9452148834), (8559361014, 8544131388),
     (7818411073, 7805888531), (7203551444, 7193060940), (6684549098, 6675624466),
     (6240198898, 6232507545), (5855172848, 5848470905), (5518106461, 5512210920)]⟩,
  ⟨110465230, 2109092212755, 175819353151183, 2568756555,
    [(53332755481, 52181602801), (29396550381, 29075553359), (20747603711, 20595970637),
     (16203122575, 16114131807), (13375704788, 13316865265), (11435898489, 11393943265),
     (10017005087, 9985487489), (8931020061, 8906421533), (8071269821, 8051502801),
     (7372571999, 7356317413), (6792774283, 6779156526), (6303367659, 6291781995),
     (5884356199, 5874371118), (5521285973, 5512585054)]⟩,
  ⟨112664854, 1467487189147, 88484876660217, 3302125461,
    [(50086808682, 48611168121), (27607412773, 27194154983), (19484859695, 19289358058),
     (15216965506, 15102144334), (12561630477, 12485678469), (10739884983, 10685711694),
     (9407348502, 9366643796), (8387458872, 8355685013), (7580034890, 7554498705),
     (6923861328, 6902860619), (6379351355, 6361755961), (5919731076, 5904760316),
     (5526221559, 5513318299)]⟩,
  ⟨114710599, 1593613065434, 88490101257584, 5248845968,
    [(50074914013, 48630982912), (27600856534, 27196617888), (19480232410, 19289019874),
     (15213351764, 15101056275), (12558647328, 12484368652), (10737334464, 10684355950),
     (9405114434, 9365308136), (8385467009, 8354394839), (7578234775, 7553262776),
     (6922217042, 6901680477), (6377836380, 6360629980), (5918325252, 5903685541),
     (5524909186, 5512291314)]⟩,
  ⟨123271661, 1109116733474, 44578020385505, 9370225262,
    [(46804136179, 44975960156), (25798032275, 25283338129), (18207828580, 17963900128),
     (14219650732, 14076257089), (11738345464, 11643441146), (10035996553, 9968280500),
     (8790794062, 8739900201), (7837747654, 7798012339), (7083241967, 7051302357),
     (6470073798, 6443803734), (5961250824, 5939238291), (5531753904, 5513023312)]⟩])

def column7 : ℕ × List Cell := (104, [
  ⟨107316476, 2057470428424, 347767212111825, 994162555,
    [(51462314519, 50678968367), (29302349447, 29077425318), (21077946375, 20969775279),
     (16684591261, 16620280821), (13917979299, 13875025105), (12001662888, 11970778518),
     (10588810039, 10565444502), (9500111452, 9481763019), (8633110025, 8618285220),
     (7924818322, 7912568305), (7334284595, 7323976450), (6833678648, 6824873320),
     (6403395714, 6395778658), (6029208264, 6022547967), (5700529097, 5694651214)]⟩,
  ⟨108372636, 1460070143984, 174778301534679, 1251645170,
    [(48686456568, 47668098031), (27721791703, 27428450238), (19941009850, 19799782486),
     (15784630664, 15700621725), (13167248714, 13111119128), (11354297691, 11313931292),
     (10017653595, 9987109660), (8987679002, 8963690717), (8167443307, 8148059954),
     (7497356593, 7481338589), (6938676034, 6925196395), (6465072583, 6453557558),
     (6057998950, 6048037446), (5703995031, 5695284450)]⟩,
  ⟨107522374, 2204497843620, 347773454759722, 1292258345,
    [(51457466593, 50689868843), (29299589065, 29079224504), (21075960760, 20969988578),
     (16683019515, 16620018210), (13916668178, 13874589114), (12000532290, 11970277497),
     (10587812537, 10564923496), (9499216509, 9481242370), (8632296756, 8617774437),
     (7924071777, 7912071756), (7333593680, 7323495934), (6833034892, 6824409312),
     (6402792493, 6395330944), (6028640292, 6022115982), (5699992088, 5694234227)]⟩,
  ⟨108721080, 1575167414624, 174784146329628, 1689115520,
    [(48678793198, 47684814900), (27717428224, 27431189732), (19937871085, 19800076480),
     (15782146123, 15700183070), (13165176156, 13110415079), (11352510497, 11313129036),
     (10016076792, 9986278537), (8986264319, 8962861910), (8166157731, 8147247938),
     (7496176491, 7480549927), (6937583869, 6924433709), (6464054965, 6452821447),
     (6057045406, 6047327466), (5703097208, 5694599633)]⟩,
  ⟨110306307, 1117886052461, 87912092040150, 2169201995,
    [(45872946063, 44594133213), (26119794810, 25749980290), (18788651583, 18610369119),
     (14872462736, 14766340336), (12406334998, 12335401861), (10698151443, 10647125056),
     (9438749818, 9400132346), (8468295768, 8437962362), (7695460148, 7670946949),
     (7064096647, 7043837608), (6537701322, 6520651459), (6091466638, 6076900837),
     (5707917123, 5695315770)]⟩,
  ⟨111136779, 1208517396295, 87916796883876, 3090067159,
    [(45862646255, 44611318904), (26113930158, 25752185189), (18784432986, 18610060636),
     (14869123437, 14765334498), (12403549416, 12334178390), (10695749397, 10645847886),
     (9436630545, 9398865021), (8466394389, 8436730545), (7693732294, 7669760416),
     (7062510553, 7042699045), (6536233418, 6519560301), (6090098927, 6075855057),
     (5706635530, 5694312746)]⟩,
  ⟨114050513, 857892840739, 44258950991356, 4205753202,
    [(43025237473, 41434616963), (24498325721, 24035968525), (17622286457, 17398997824),
     (13949207451, 13816177017), (11636172412, 11547206034), (10034029768, 9970008057),
     (8852809493, 8804344542), (7942599455, 7904523671), (7217740057, 7186965422),
     (6625570448, 6600133559), (6131852781, 6110443169), (5713319531, 5695027667)]⟩,
  ⟨126878773, 420062405806, 11239908746308, 8093007811,
    [(37280060310, 34785810126), (21227054492, 20489538899), (15269175500, 14910881428),
     (12086564203, 11872455354), (10082389658, 9938938946), (8694181761, 8590825752),
     (7670690301, 7592380268), (6882020974, 6820457212), (6253952342, 6204168015),
     (5740855377, 5699688991)]⟩])

def column8 : ℕ × List Cell := (90, [
  ⟨105389294, 1004438404093, 343725510630207, 419843898,
    [(41277359419, 40733066379), (25354216314, 25185709317), (19064965546, 18980266522),
     (15573580625, 15521619760), (13312162878, 13276601589), (11710469547, 11684386635),
     (10507571348, 10487503320), (9565920338, 9549929814), (8805624109, 8792537075),
     (8176866495, 8165927216), (7646851832, 7637550274), (7193041954, 7185020550),
     (6799398379, 6792398488), (6454173441, 6448003011), (6148550445, 6143063661)]⟩,
  ⟨106053250, 746475777183, 172561537565617, 549988542,
    [(39343451121, 38630286088), (24166331963, 23944878479), (18171742346, 18060316748),
     (14843934223, 14775542251), (12688467404, 12641646485), (11161815890, 11127467387),
     (10015275336, 9988843930), (9117742136, 9096678846), (8393066965, 8375826774),
     (7793767619, 7779355782), (7288584966, 7276330035), (6856036784, 6845467979),
     (6480836022, 6471612770), (6151785407, 6143654800)]⟩,
  ⟨105452459, 1066262522590, 343730372672577, 524716368,
    [(41273994377, 40740648098), (25352149370, 25187057912), (19063411318, 18980433594),
     (15572311025, 15521407523), (13311077634, 13276240561), (11709514878, 11683963431),
     (10506714742, 10487055775), (9565140498, 9549476011), (8804906251, 8792086112),
     (8176199894, 8165483749), (7646228440, 7637116637), (7192455558, 7184597813),
     (6798844074, 6791987015), (6453647280, 6447602768), (6148049198, 6142674390)]⟩,
  ⟨106160132, 797136577365, 172566070411951, 706393846,
    [(39338091947, 38642009499), (24163040143, 23946948086), (18169267079, 18060548814),
     (14841912254, 14775185012), (12686739042, 12641059026), (11160295481, 11126784566),
     (10013911104, 9988124560), (9116500162, 9095950964), (8391923702, 8375104420),
     (7792705990, 7778646094), (7287592150, 7275636548), (6855102888, 6844792269),
     (6479953234, 6470955329), (6150947441, 6143015509)]⟩,
  ⟨107069985, 592450015601, 86687710713913, 933310070,
    [(37368092720, 36464894041), (22952987289, 22671487232), (17259374394, 17117558300),
     (14098649065, 14011548707), (12051404056, 11991752752), (10601402754, 10557630569),
     (9512427779, 9478738659), (8659957981, 8633107323), (7971667345, 7949687888),
     (7402457658, 7384082494), (6922639246, 6907013060), (6511808470, 6498331469),
     (6155445810, 6143684038)]⟩,
  ⟨107281706, 633796199260, 86691343697900, 1221820943,
    [(37360831842, 36477054840), (22948527365, 22673167190), (17256020779, 17117312757),
     (14095909600, 14010722759), (12049062385, 11990723468), (10599342829, 10556534607),
     (9510579449, 9477632754), (8658275292, 8632016663), (7970118395, 7948623759),
     (7401019309, 7383049594), (6921294129, 6906012827), (6510543181, 6497363694),
     (6154249764, 6142747691)]⟩,
  ⟨108623254, 471154356110, 43578584979079, 1641923470,
    [(35352031335, 34218165818), (21714641204, 21359534925), (16328206767, 16149012532),
     (13338007034, 13227857851), (11401213784, 11325739308), (10029442101, 9974040189),
     (8999218864, 8956568674), (8192741016, 8158742109), (7541584632, 7513749821),
     (7003084611, 6979811651), (6549153080, 6529359992), (6160487205, 6143415089)]⟩,
  ⟨112822330, 253974902197, 11029137171765, 2720303862,
    [(31228207980, 29411763638), (19181622841, 18603521484), (14423517337, 14130160698),
     (11782125156, 11601288875), (10071259326, 9947136936), (8859505156, 8768288407),
     (7949457718, 7879178145), (7237055714, 7180997075), (6661856886, 6615939636),
     (6186173028, 6147766284)]⟩,
  ⟨130376757, 146037568537, 2787510303784, 8241292516,
    [(26923988472, 24269781933), (16537797897, 15671480685), (12435507499, 11991903215),
     (10158181413, 9883452317), (8683126172, 8494022785), (7638389460, 7499153411),
     (6853774898, 6746350853), (6239564074, 6153788516)]⟩])

def column9 : ℕ × List Cell := (77, [
  ⟨104105306, 516127036036, 340387721773352, 195583451,
    [(33633784919, 33253980228), (22166002908, 22039903720), (17368307032, 17302269985),
     (14608278137, 14566568163), (12773255502, 12744056867), (11446405604, 11424589909),
     (10432693606, 10415644291), (9627436711, 9613666288), (8968901058, 8957495536),
     (8418083760, 8408447573), (7949008392, 7940735214), (7543636867, 7536439034),
     (7189011772, 7182679340), (6875560315, 6869936110), (6596040972, 6591004752)]⟩,
  ⟨104559077, 400376892562, 170736039769425, 267098371,
    [(32280959257, 31779674632), (21274436953, 21107533081), (16669715080, 16582225258),
     (14020700688, 13965414228), (12259486746, 12220772826), (10986005703, 10957075091),
     (10013067458, 9990454593), (9240199787, 9221933890), (8608151903, 8593021726),
     (8079489701, 8066705839), (7629281589, 7618305382), (7240215008, 7230665065),
     (6899853724, 6891451664), (6599009981, 6591547379)]⟩,
  ⟨104128644, 543188335071, 340391488992941, 238579112,
    [(33631439043, 33259275723), (22164456882, 22040913399), (17367095634, 17302400288),
     (14607259245, 14566397756), (12772364598, 12743760377), (11445607244, 11424235885),
     (10431965951, 10415264013), (9626765221, 9613275442), (8968275499, 8957102472),
     (8417496618, 8408056893), (7948453968, 7940349484), (7543110717, 7536059668),
     (7188510356, 7182307073), (6875080761, 6869571270), (6595580914, 6590647423)]⟩,
  ⟨104599562, 423513148138, 170739538854219, 333371444,
    [(32277197209, 31787925776), (21271957614, 21109093921), (16667772378, 16582407554),
     (14019066705, 13965125348), (12258058016, 12220286954), (10984725385, 10956499843),
     (10011900527, 9989839030), (9239122927, 9221302567), (8607148702, 8592387682),
     (8078548111, 8066076229), (7628392466, 7617684176), (7239371228, 7230054423),
     (6899049610, 6890852692), (6598240927, 6590960551)]⟩,
  ⟨105195350, 328550417233, 85682558025663, 457380734,
    [(30889178107, 30249293801), (20357197781, 20143405610), (15951006722, 15838806106),
     (13416203567, 13345259761), (11730923687, 11681228053), (10512348290, 10475202248),
     (9581357903, 9552318693), (8841812124, 8818352233), (8237014742, 8217580285),
     (7731145608, 7714723637), (7300348045, 7286247240), (6928055921, 6915786722),
     (6602369183, 6591574217)]⟩,
  ⟨105271993, 348071141243, 85685351709512, 576797466,
    [(30884043007, 30257924384), (20353813546, 20144682628), (15948354984, 15838611723),
     (13413973222, 13344586717), (11728973507, 11680370242), (10510600689, 10474271905),
     (9579765072, 9551365177), (8840342238, 8817399081), (8235645399, 8216639174),
     (7729860362, 7713800354), (7299134416, 7285344490), (6926904183, 6914905538),
     (6601271587, 6590714709)]⟩,
  ⟨106093052, 270074810691, 43021846417379, 798036437,
    [(29457708752, 28647472452), (19413802504, 19141857946), (15211803587, 15068861538),
     (12794468532, 12704016032), (11187288059, 11123896684), (10025184003, 9977785771),
     (9137337665, 9100275316), (8432063990, 8402117345), (7855294188, 7830482733),
     (7372868092, 7351900368), (6962034593, 6944028988), (6606995267, 6591327341)]⟩,
  ⟨108579903, 159175629049, 10857654629037, 1407586573,
    [(26491862198, 25167831747), (17459191582, 17008015267), (13680256255, 13441854385),
     (11506302139, 11355040115), (10060935021, 9954755410), (9015833355, 8936356018),
     (8217376725, 8155182341), (7583111068, 7532828219), (7064411320, 7022731918),
     (6630556611, 6595321245)]⟩,
  ⟨114495993, 99143478489, 2735999049877, 3327785640,
    [(23335018518, 21352328773), (15378705952, 14686809833), (12050079026, 11681353449),
     (10135179305, 9900202675), (8862046136, 8696662055), (7941481679, 7817466447),
     (7238171353, 7140998928), (6679486549, 6600848297)]⟩,
  ⟨147727708, 44054791684, 330698694876, 9013393840,
    [(18306108683, 15122823467), (12064454217, 10882950845), (9453176826, 8808498397),
     (7950955502, 7534967283), (6952194171, 6657140507)]⟩])

def column10 : ℕ × List Cell := (71, [
  ⟨103607329, 379572775186, 338975095048316, 138424019,
    [(30600483049, 30281716825), (20832946878, 20723641966), (16637002666, 16578666580),
     (14183164198, 14145819410), (12531941471, 12505524341), (11326546453, 11306639843),
     (10398314846, 10382644855), (9655962157, 9643226422), (9045277398, 9034670534),
     (8531802277, 8522796530), (8092464020, 8084697518), (7711163912, 7704379304),
     (7376287388, 7370296080), (7079219647, 7073879910), (6813420015, 6808623044)]⟩,
  ⟨103990014, 300331779900, 169964921598690, 192846959,
    [(29463766778, 29041625327), (20059065313, 19913914406), (16018987858, 15941448711),
     (13656302138, 13606641006), (12066417389, 12031277991), (10905799185, 10879314944),
     (10012048601, 9991198064), (9297272090, 9280324175), (8709272441, 8695156386),
     (8214871382, 8202885408), (7791853225, 7781516062), (7424717274, 7415686619),
     (7102280410, 7094305387), (6816247845, 6809139907)]⟩,
  ⟨103622303, 397886763718, 338978411457433, 167258701,
    [(30598515043, 30286163224), (20831607051, 20724517367), (16635932692, 16578781705),
     (14182252037, 14145666819), (12531135506, 12505256070), (11325818010, 11306316774),
     (10397646100, 10382295320), (9655341154, 9642864923), (9044695670, 9034304976),
     (8531253572, 8522431392), (8091943570, 8084335396), (7710667984, 7704021704),
     (7375812998, 7369943853), (7078764362, 7073533512), (6812981824, 6808282679)]⟩,
  ⟨104016374, 316299167280, 169967996899415, 238086243,
    [(29460600597, 29048577953), (20056909763, 19915272231), (16017266455, 15941610307),
     (13654834630, 13606381478), (12065120730, 12030836925), (10904627246, 10878788284),
     (10010972705, 9990630423), (9296273004, 9279738359), (8708336541, 8694564798),
     (8213988611, 8202295056), (7791015911, 7780930988), (7423919412, 7415109150),
     (7101517198, 7093736829), (6815515370, 6808580942)]⟩,
  ⟨104511581, 250279478875, 85258856169121, 332871190,
    [(28290434917, 27749611653), (19260255690, 19073668506), (15381065729, 15281277227),
     (13112468944, 13048521001), (11585897974, 11540633744), (10471498922, 10437375770),
     (9613340055, 9586471086), (8927027999, 8905185406), (8362444185, 8344249549),
     (7887731597, 7872281289), (7481559239, 7468233454), (7129043696, 7117401532),
     (6819447195, 6809165471)]⟩,
  ⟨104561073, 263959952679, 85261307297262, 414334273,
    [(28286098285, 27756912019), (19257303292, 19074783480), (15378707970, 15281104301),
     (13110458938, 13047914200), (11584121975, 11539852293), (10469893749, 10436521016),
     (9611866429, 9585588723), (8925659577, 8904297869), (8361162309, 8343368391),
     (7886522489, 7871412559), (7480412393, 7467380253), (7127950887, 7116565320),
     (6818401844, 6808346771)]⟩,
  ⟨105229879, 208900686071, 42787683584838, 582966237,
    [(27079335673, 26391811179), (18435733863, 18197482181), (14722610066, 14594998148),
     (12551130765, 12469290183), (11089911528, 11031955700), (10023219337, 9979514976),
     (9201797818, 9167376911), (8544866435, 8516880014), (8004452169, 7981136787),
     (7550061788, 7530261061), (7161277463, 7144198029), (6823852933, 6808930317)]⟩,
  ⟨107236561, 128299172333, 10785821603995, 1066079369,
    [(24555155183, 23421303623), (16717260401, 16318514674), (13350252726, 13135583808),
     (11381186281, 11243156522), (10056173528, 9958273596), (9088912270, 9015008503),
     (8344058958, 8285809571), (7748362953, 7700975595), (7258323009, 7218827343),
     (6846288294, 6812734496)]⟩,
  ⟨111655784, 82915014178, 2714476023245, 2517028423,
    [(21844001120, 20126774909), (14871494486, 14253454580), (11876240786, 11540747977),
     (10124580522, 9907943181), (8945863472, 8791811458), (8085398293, 7968903053),
     (7422784823, 7330850670), (6892860084, 6817998698)]⟩,
  ⟨128729110, 39247488188, 328209406741, 6097287553,
    [(17463609338, 14643183849), (11889304004, 10811433738), (9494690481, 8896009534),
     (8094291790, 7702991984), (7151943639, 6871594306)]⟩,
  ⟨136278627, 57687395603, 673210668981, 9125237952,
    [(18840980642, 16751394985), (12827024600, 12057291711), (10243545654, 9822090781),
     (8732696202, 8459323938), (7716024165, 7521090046), (6973852083, 6826165860)]⟩])

def column11 : ℕ × List Cell := (50, [
  ⟨102169883, 129473120803, 334629941908737, 42223610,
    [(21981745255, 21820238979), (16767654956, 16705652260), (14311550271, 14276192407),
     (12790351696, 12766625928), (11722682770, 11705275068), (10916837314, 10903322152),
     (10278878881, 10267967995), (9756468448, 9747404498), (9317752926, 9310056957),
     (8942051578, 8935403507), (8615255326, 8609431798), (8327353409, 8322193050),
     (8071013032, 8066395864), (7840719307, 7836553966), (7632231283, 7628446767)]⟩,
  ⟨102376058, 109790380112, 167598824401284, 63186334,
    [(21403495017, 21187078181), (16326566209, 16243278381), (13935071641, 13887536123),
     (12453889608, 12421979077), (11414306705, 11390887918), (10629659763, 10611474602),
     (10008483419, 9993800646), (9499815478, 9487617026), (9072640776, 9062282655),
     (8706822601, 8697874360), (8388623028, 8380784253), (8108294639, 8101348257),
     (7858697534, 7852482142), (7634461898, 7628854578)]⟩,
  ⟨102173195, 133841622123, 334631919812710, 49564877,
    [(21980749675, 21822495242), (16766895528, 16706149210), (14310902084, 14276262221),
     (12789772406, 12766528947), (11722151835, 11705098234), (10916342877, 10903102754),
     (10278413338, 10267724561), (9756026566, 9747147169), (9317330914, 9309791673),
     (8941646582, 8935133918), (8614865130, 8609160229), (8326976253, 8321921022),
     (8070647486, 8066124388), (7840364191, 7836283721), (7631885610, 7628178210)]⟩,
  ⟨102382214, 113869411582, 167600648623208, 75513706,
    [(21401875257, 21190650048), (16325330657, 16244058334), (13934017071, 13887635260),
     (12452947131, 12421812223), (11413442900, 11390593839), (10628855338, 10611112843),
     (10007726004, 9993400792), (9499096557, 9487195261), (9071954182, 9061848449),
     (8706163691, 8697433527), (8387988199, 8380340493), (8107681024, 8100903983),
     (7858102808, 7852038954), (7633884142, 7628413548)]⟩,
  ⟨102639213, 96562056953, 83962296965635, 113161774,
    [(20799652213, 20518837558), (15865955476, 15757557287), (13541930580, 13480000168),
     (12102536167, 12060940900), (11092282337, 11061746538), (10329772126, 10306055537),
     (9726120624, 9706968908), (9231803398, 9215890372), (8816680297, 8803166831),
     (8461182710, 8449507797), (8151960294, 8141732337), (7879540626, 7870476626),
     (7636985241, 7628874748)]⟩,
  ⟨102650653, 100249710710, 83963742694584, 135778006,
    [(20797406830, 20522638885), (15864242700, 15758205963), (13540468689, 13479892743),
     (12101229663, 12060545915), (11091084892, 11061219051), (10328656996, 10305461164),
     (9725070660, 9706339706), (9230806798, 9215243529), (8815728510, 8802512159),
     (8460269301, 8448851147), (8151080265, 8141077295), (7878690007, 7869825424),
     (7636160806, 7628228781)]⟩,
  ⟨102981326, 85022743991, 42073201724694, 203973860,
    [(20168548878, 19806570883), (15384550436, 15244267159), (13131041135, 13050785473),
     (11735320847, 11681380684), (10755720153, 10716105444), (10016346037, 9985569553),
     (9431010537, 9406152887), (8951691892, 8931034786), (8549164461, 8531620263),
     (8204453387, 8189294738), (7904613401, 7891332469), (7640459496, 7628689210)]⟩,
  ⟨103945566, 60316944656, 10567847106374, 428864868,
    [(18825580134, 18209141963), (14360135119, 14118062136), (12256680866, 12117556577),
     (10953897791, 10860174426), (10039526039, 9970597043), (9349384832, 9295783804),
     (8803025229, 8759703370), (8355623107, 8319603689), (7979898882, 7949295293),
     (7658141180, 7631690499)]⟩,
  ⟨105789726, 44353181143, 2649425971080, 1084997613,
    [(17336695889, 16365357077), (13224415594, 12834958302), (11287320087, 11061823646),
     (10087571988, 9935082644), (9245516397, 9133107460), (8609957326, 8522408644),
     (8106808407, 8035969706), (7694790585, 7635842848)]⟩,
  ⟨111615506, 26192525261, 320746473269, 3059128448,
    [(14808699034, 13081113953), (11296061930, 10564804684), (9641429205, 9209202013),
     (8616625596, 8321137691), (7897356602, 7678064718)]⟩,
  ⟨110479667, 34353618434, 655885129135, 2895340029,
    [(15621936261, 14380777922), (11916398536, 11408226804), (10170899697, 9874379619),
     (9089817785, 8888488743), (8331049283, 8182269778), (7758352884, 7642283146)]⟩,
  ⟨139775613, 25696700507, 153467638732, 9413290167,
    [(13597328352, 12091667635), (10372029494, 9738076218), (8852747860, 8478821385),
     (7911774508, 7656431718)]⟩])

def column12 : ℕ × List Cell := (33, [
  ⟨101262867, 54204899902, 331754204279451, 16460116,
    [(16817484364, 16735830621), (14065388646, 14031040184), (12669317184, 12648650107),
     (11763659384, 11749252793), (11106004071, 11095116628), (10596047911, 10587388194),
     (10183198140, 10176062699), (9838596401, 9832562884), (9544328654, 9539125071),
     (9288563032, 9284004702), (9063104362, 9059060570), (8862058603, 8858433692),
     (8681055086, 8677777105), (8516769595, 8513783163), (8366619238, 8363880886)]⟩,
  ⟨101375706, 48615239602, 166038090678336, 26120394,
    [(16524179321, 16413715657), (13820081480, 13773510160), (12448358178, 12420315647),
     (11558495488, 11538940227), (10912310000, 10897528208), (10411247722, 10399488709),
     (10005598250, 9995907995), (9667006532, 9658812072), (9377870956, 9370803229),
     (9126566011, 9120374377), (8905039448, 8899546490), (8707500024, 8702575890),
     (8529653296, 8525200307), (8368233023, 8364175987)]⟩,
  ⟨101263864, 55405156559, 331755338165788, 18931748,
    [(16816981648, 16736972746), (14064968197, 14031315659), (12668938467, 12648690931),
     (11763307740, 11749193886), (11105672086, 11095006001), (10595731169, 10587247586),
     (10182893739, 10175903470), (9838302301, 9832391562), (9544043351, 9538945675),
     (9288285375, 9283819830), (9062833444, 9058871973), (8861793694, 8858242584),
     (8680795588, 8677584350), (8516515008, 8513589386), (8366369140, 8363686549)]⟩,
  ⟨101377620, 49799922908, 166039132313406, 30520242,
    [(16523353976, 16415541917), (13819391199, 13773946655), (12447736411, 12420374165),
     (11557918167, 11538837931), (10911764956, 10897342522), (10410727704, 10399254716),
     (10005098493, 9995644034), (9666523687, 9658528682), (9377402553, 9370506894),
     (9126110160, 9120069293), (8904594662, 8899235477), (8707065104, 8702260906),
     (8529227259, 8524882741), (8367815049, 8363856847)]⟩,
  ⟨101515412, 44665509833, 83110233601388, 48461429,
    [(16215002067, 16070182809), (13561499510, 13500276721), (12215441969, 12178542960),
     (11342229141, 11316485857), (10708134170, 10688669387), (10216447066, 10200959792),
     (9818387537, 9805623219), (9486131072, 9475335973), (9202405395, 9193093884),
     (8955802515, 8947644717), (8738420847, 8731183217), (8544577503, 8538089090),
     (8370058394, 8364190582)]⟩,
  ⟨101518930, 45784119297, 83111055619479, 56747102,
    [(16213846744, 16072147678), (13560533250, 13500643515), (12214571616, 12178478905),
     (11341421004, 11316241256), (10707371213, 10688332985), (10215719141, 10200571503),
     (9817687974, 9805203720), (9485455183, 9474897033), (9201749722, 9192642656),
     (8955164412, 8947185772), (8737798232, 8730719583), (8543968700, 8537622833),
     (8369462025, 8363723144)]⟩,
  ⟨101691709, 41067018825, 41605552366353, 90203220,
    [(15888586778, 15699800474), (13288500422, 13208403386), (11969539625, 11921205914),
     (11113904964, 11080163197), (10492574610, 10467052578), (10010785389, 9990473567),
     (9620738977, 9603995371), (9295170985, 9281008607), (9017156834, 9004939539),
     (8775518181, 8764813738), (8562512503, 8553014830), (8372571313, 8364056323)]⟩,
  ⟨102184468, 32740850792, 10426315846406, 213730104,
    [(15182172555, 14852209205), (12697687291, 12556007277), (11437368127, 11351517867),
     (10619775395, 10559717221), (10026069688, 9980584336), (9565701047, 9529470493),
     (9192996287, 9163112190), (8881903204, 8856614500), (8616249696, 8594426381),
     (8385354414, 8366227973)]⟩,
  ⟨103070091, 26728239303, 2607479290105, 589156981,
    [(14378638946, 13841744247), (12025647867, 11790720513), (10832032517, 10688718562),
     (10057711802, 9957107123), (9495428639, 9419074992), (9059425528, 8998521403),
     (8706446588, 8656159933), (8411818458, 8369232019)]⟩,
  ⟨105738119, 18879785906, 316039534505, 1978934876,
    [(12958094967, 11939482989), (10837568680, 10369279284), (9761877085, 9470796824),
     (9064055727, 8857692258), (8557323577, 8399746262)]⟩,
  ⟨105048761, 22580930904, 644808429340, 1636042807,
    [(13423476555, 12709731343), (11226792940, 10908473396), (10112468577, 9916912491),
     (9389585418, 9251804171), (8864654311, 8759850703), (8457614565, 8373890199)]⟩,
  ⟨110676827, 18643139940, 151807124764, 4281872500,
    [(12248400152, 11335505521), (10244011809, 9826351421), (9227234178, 8968120213),
     (8567631417, 8384118985)]⟩,
  ⟨118350120, 26623100023, 316903619042, 8161189466,
    [(12738903152, 12321771310), (10654246490, 10472733716), (9596750686, 9486242947),
     (8910733280, 8833238202), (8412572725, 8353795071)]⟩])

def column13 : ℕ × List Cell := (28, [
  ⟨101031774, 41958560982, 331011622965963, 12510567,
    [(15543714671, 15479656581), (13356863999, 13329182822), (12223189394, 12206269089),
     (11477682116, 11465754397), (10930880012, 10921787172), (10503504589, 10496220671),
     (10155226617, 10149188613), (9862882991, 9857750767), (9612011165, 9607564511),
     (9393010667, 9389099356), (9199202217, 9195719479), (9025762842, 9022630248),
     (8869103177, 8866261530), (8726484221, 8723887814), (8595771310, 8593384164)]⟩,
  ⟨101122610, 38257448444, 165635817654192, 20198725,
    [(15313393049, 15226489899), (13158946407, 13121312080), (12042070217, 12019049198),
     (11307609619, 11291375344), (10768909848, 10756531268), (10347867132, 10337949678),
     (10004749829, 9996527889), (9716738054, 9709748961), (9469583563, 9463527711),
     (9253828142, 9248501106), (9062891482, 9058147953), (8892022074, 8887755301),
     (8737683740, 8733813144), (8597178064, 8593641423)]⟩,
  ⟨101032467, 42745565532, 331012544695738, 14308357,
    [(15543320431, 15480552914), (13356525224, 13329404865), (12222879373, 12206302516),
     (11477391003, 11465705622), (10930602768, 10921694773), (10503238185, 10496102395),
     (10154969047, 10149053866), (9862632835, 9857605031), (9611767372, 9607411203),
     (9392772429, 9388940719), (9198968895, 9195557044), (9025533919, 9022465090),
     (8868878227, 8866094427), (8726262888, 8723719339), (8595553293, 8593214747)]⟩,
  ⟨101123949, 39047026107, 165636663453963, 23455393,
    [(15312744067, 15227927360), (13158388731, 13121664901), (12041559874, 12019097246),
     (11307130402, 11291290410), (10768453461, 10756375755), (10347428589, 10337752313),
     (10004325827, 9996303907), (9716326258, 9709507240), (9469182242, 9463273786),
     (9253435965, 9248238609), (9062507397, 9057879359), (8891645230, 8887482353),
     (8737313437, 8733537100), (8596813716, 8593363208)]⟩,
  ⟨101234333, 35603414035, 82891074624618, 37886673,
    [(15069935761, 14955658569), (12949741210, 12900120915), (11850621480, 11820241308),
     (11127837575, 11106403974), (10597702227, 10581354725), (10183353385, 10170253730),
     (9845691072, 9834829553), (9562258201, 9553024421), (9319033053, 9311031633),
     (9106707782, 9099668896), (8918806695, 8912538514), (8750653824, 8745015403),
     (8598769211, 8593654146)]⟩,
  ⟨101236779, 36358549727, 82891741308141, 44072296,
    [(15069024707, 14957210093), (12948958333, 12900418299), (11849905050, 11820188557),
     (11127164841, 11106200287), (10597061542, 10581072158), (10182737750, 10169925263),
     (9845095850, 9834472554), (9561680114, 9552648932), (9318469670, 9310643860),
     (9106157235, 9099272870), (8918267508, 8912136955), (8750124802, 8744610202),
     (8598249372, 8593246649)]⟩,
  ⟨101374342, 33154284936, 41485543739981, 71246912,
    [(14812139894, 14662674842), (12728214734, 12663089277), (11647897242, 11607976614),
     (10937477736, 10909296346), (10416411220, 10394909386), (10009150492, 9991916382),
     (9677264443, 9662972392), (9398680155, 9386528375), (9159615770, 9149084728),
     (8950922670, 8941657714), (8766235938, 8757984878), (8600959596, 8593537104)]⟩,
  ⟨101764184, 27355586298, 10390169873402, 174933141,
    [(14251451078, 13988208912), (12246409424, 12130370054), (11206985547, 11135569465),
     (10523457785, 10472939828), (10022115371, 9983523678), (9630270817, 9599313341),
     (9310947761, 9285259890), (9042908816, 9021058055), (8812893814, 8793950826),
     (8612100442, 8595430234)]⟩,
  ⟨102454729, 23029148143, 2596818830008, 495605308,
    [(13608841170, 13176445558), (11694208530, 11500080987), (10701653149, 10581396030),
     (10048946228, 9963594198), (9570209765, 9504874739), (9196033812, 9143551567),
     (8891109301, 8847517756), (8635156457, 8598048880)]⟩,
  ⟨104514727, 17146651775, 314869035567, 1755923477,
    [(12459180218, 11623075215), (10706293781, 10312463504), (9797588461, 9549141304),
     (9200021552, 9021989487), (8761728254, 8624640279)]⟩,
  ⟨103958512, 19959267240, 642016685771, 1401537668,
    [(12837827105, 12256264720), (11031668704, 10765697240), (10095346925, 9929456990),
     (9479619363, 9361461143), (9028005896, 8937361505), (8675029023, 8602109164)]⟩,
  ⟨107986269, 16964119505, 151415268447, 3709109612,
    [(11877745284, 11122240268), (10206661132, 9852466681), (9340362536, 9117334160),
     (8770682395, 8611023842)]⟩,
  ⟨110354304, 22952262331, 315568270526, 5318664906,
    [(12280129298, 11938088358), (10552433598, 10399696325), (9656787285, 9562353887),
     (9067808012, 9000851305), (8635813429, 8584590879)]⟩,
  ⟨140772070, 13801201599, 28959284919, 9714118588,
    [(10586252657, 9641586625), (9096869055, 8638596383)]⟩])

def column14 : ℕ × List Cell := (23, [
  ⟨100815623, 32478998076, 330314416208163, 9519583,
    [(14366421312, 14317769658), (12684030309, 12662433601), (11792771212, 11779360155),
     (11198657020, 11189096550), (10758517381, 10751165492), (10411769517, 10405838188),
     (10127331928, 10122385500), (9887229532, 9883003174), (9680173639, 9676494976),
     (9498632789, 9495383678), (9337343812, 9334439934), (9192491105, 9189870288),
     (9061224746, 9058839904), (8941362802, 8939177465), (8831199594, 8829184968)]⟩,
  ⟨100886457, 30106451669, 165258425500982, 15637227,
    [(14191325459, 14125137751), (12529439193, 12499996639), (11649042632, 11630746571),
     (11062169418, 11049121900), (10627394136, 10617358608), (10284872385, 10276774805),
     (10003901480, 9997147820), (9766725417, 9760954472), (9562193091, 9557169705),
     (9382864835, 9378427810), (9223541625, 9219575899), (9080454361, 9076875087),
     (8950787857, 8947530767), (8832386774, 8829402085)]⟩,
  ⟨100816097, 32978579723, 330315141035047, 10828067,
    [(14366121999, 14318450664), (12683766047, 12662606870), (11792525519, 11779386652),
     (11198423705, 11189057451), (10758293235, 10751090779), (10411552596, 10405741869),
     (10127120933, 10122275107), (9887023540, 9882883156), (9679971960, 9676368141),
     (9498434893, 9495251894), (9337149276, 9334304491), (9192299587, 9189732108),
     (9061035962, 9058699660), (8941176516, 8939035660), (8831015603, 8829041985)]⟩,
  ⟨100887375, 30615915825, 165259089899186, 18049468,
    [(14190831426, 14126233106), (12529003014, 12500272732), (11648637102, 11630784763),
     (11061784318, 11049053630), (10627024172, 10617232517), (10284514345, 10276613643),
     (10003553221, 9996963823), (9766385415, 9760754868), (9561860209, 9556959060),
     (9382538196, 9378209158), (9223220532, 9219351336), (9080138250, 9076646108),
     (8950476259, 8947298467), (8832079298, 8829167281)]⟩,
  ⟨100973071, 28379908696, 82685656307246, 29658556,
    [(14005731415, 13918430543), (12365579285, 12326645080), (11496696543, 11472481153),
     (10917498452, 10900222100), (10488409158, 10475117506), (10150366904, 10139640096),
     (9873070534, 9864122880), (9638996258, 9631349839), (9437138804, 9430482400),
     (9260155802, 9254276028), (9102916219, 9097660739), (8961700250, 8956956714),
     (8833729523, 8829412824)]⟩,
  ⟨100974736, 28873420708, 82686179395319, 34280932,
    [(14005035893, 13919616609), (12364965213, 12326878500), (11496125620, 11472439097),
     (10916956292, 10900057892), (10487888306, 10474887727), (10149862839, 10139371095),
     (9872580239, 9863828756), (9638517588, 9631038871), (9436670157, 9430159784),
     (9259695944, 9253945193), (9102464170, 9097324034), (8961255214, 8956615802),
     (8833290842, 8829068910)]⟩,
  ⟨101080932, 26766165187, 41373172198801, 56363877,
    [(13808621955, 13694061520), (12191552483, 12140288674), (11334897950, 11302977404),
     (10763851195, 10741064428), (10340800683, 10323263435), (10007515861, 9993359406),
     (9734122018, 9722311584), (9503341983, 9493247842), (9304325367, 9295537299),
     (9129833132, 9122069797), (8974806459, 8967866962), (8835577890, 8829314044)]⟩,
  ⟨101380019, 22856098226, 10356397882160, 143421820,
    [(13377786156, 13174470266), (11811170046, 11719161546), (10981243557, 10923729210),
     (10428013742, 10386875552), (10018162614, 9986463886), (9695276443, 9669668078),
     (9430412621, 9409035865), (9206833037, 9188554886), (9014025837, 8998107344),
     (8844977846, 8830911749)]⟩,
  ⟨101902765, 19841997754, 2586883303237, 417887431,
    [(12880256517, 12543124223), (11371904005, 11216605682), (10572843088, 10475151095),
     (10040188293, 9970085500), (9645579828, 9591456050), (9334702030, 9290919198),
     (9079688687, 9043105839), (8864424191, 8833121650)]⟩,
  ⟨103448399, 15572616583, 313792346938, 1562357494,
    [(11979474768, 11315052551), (10576609007, 10255959032), (9833430478, 9628133866),
     (9338026938, 9189334190), (8971015447, 8855555587)]⟩,
  ⟨103015894, 17641980769, 639427625605, 1205424653,
    [(12277728806, 11818977194), (10839935772, 10624789818), (10078254262, 9942017357),
     (9570516616, 9472417824), (9194367608, 9118469410), (8898032415, 8836547924)]⟩,
  ⟨105863269, 15436313384, 151066305909, 3243661009,
    [(11518306986, 10912987369), (10169446639, 9878651348), (9454877878, 9269030769),
     (8978545637, 8844069572)]⟩,
  ⟨106839730, 19787565897, 314339368435, 4028501480,
    [(11837877546, 11566352763), (10451593638, 10327168301), (9717199469, 9639075488),
     (9227651592, 9171644913), (8864978171, 8821763035)]⟩,
  ⟨118805320, 13029619674, 29131115017, 7739940675,
    [(10479100249, 9704633333), (9251937019, 8867324764)]⟩,
  ⟨122294599, 15436313384, 69602026275, 8657438385,
    [(10938020171, 10416694268), (9657114765, 9408593127), (8978545637, 8820191817)]⟩])

def column15 : ℕ × List Cell := (17, [
  ⟨100575247, 23885870289, 329536542748025, 6868510,
    [(13070768957, 13038037654), (11921216952, 11906210830), (11296228569, 11286732013),
     (10872766100, 10865904541), (10555266049, 10549934229), (10302744388, 10298405946),
     (10093959423, 10090315183), (9916524726, 9913391466), (9762606952, 9759864650),
     (9626948267, 9624514199), (9505854707, 9503669538), (9396635458, 9394655240),
     (9297271994, 9295463304), (9206212778, 9204549631), (9122240496, 9120702305)]⟩,
  ⟨100624454, 22583531628, 164837731465938, 11518255,
    [(12952833906, 12908154756), (11813654090, 11793129125), (11194304857, 11181306915),
     (10774663209, 10765268589), (10460027900, 10452726252), (10209784694, 10203842612),
     (10002883556, 9997891789), (9827049819, 9822757660), (9674520815, 9670764004),
     (9540086152, 9536751454), (9420085197, 9417091380), (9311851412, 9309138305),
     (9213384485, 9210906325), (9123146879, 9120868081)]⟩,
  ⟨100575534, 24156889077, 329537050606157, 7762868,
    [(13070567677, 13038496014), (11921033375, 11906331250), (11296054616, 11286750779),
     (10872598668, 10865876477), (10555103505, 10549880039), (10302585733, 10298335489),
     (10093803984, 10090233847), (9916372019, 9913302484), (9762456615, 9759770095),
     (9626800019, 9624415469), (9505708324, 9503567614), (9396490757, 9394550830),
     (9297128823, 9295356937), (9206071009, 9204441706), (9122100020, 9120593133)]⟩,
  ⟨100625011, 22865379088, 164838196396610, 13202267,
    [(12952500618, 12908894605), (11813350113, 11793321654), (11194016817, 11181334053),
     (10774385967, 10765219425), (10459758754, 10452634499), (10209521986, 10203724337),
     (10002626172, 9997755781), (9826796959, 9822609192), (9674271880, 9670606459),
     (9539840676, 9536587112), (9419842809, 9416921842), (9311611809, 9308964729),
     (9213147416, 9210729570), (9122912132, 9120688801)]⟩,
  ⟨100684255, 21618930874, 82456892846623, 22144465,
    [(12827412620, 12768266424), (11699263393, 11672025406), (11085911271, 11068647714),
     (10670332981, 10657850019), (10358744261, 10349039846), (10110924140, 10103025350),
     (9906026410, 9899390066), (9731895257, 9726188495), (9580843180, 9575847851),
     (9447710237, 9443275929), (9328871242, 9324890035), (9221685477, 9218077421),
     (9124171997, 9120876280)]⟩,
  ⟨100685254, 21896175410, 82457258395571, 25406673,
    [(12826941786, 12769070629), (11698833968, 11672188771), (11085504359, 11068617723),
     (10669941323, 10657731346), (10358364040, 10348872053), (10110553015, 10102827240),
     (9905662806, 9899171892), (9731538045, 9725956385), (9580491512, 9575605719),
     (9447363456, 9443026403), (9328528823, 9324634949), (9221346992, 9217818096),
     (9123837092, 9120613690)]⟩,
  ⟨100758224, 20703412720, 41248167468435, 42631981,
    [(12693733659, 12615810575), (11577341271, 11541339793), (10970381106, 10947537999),
     (10559133703, 10542607069), (10250792158, 10237939826), (10005554658, 9995091310),
     (9802792238, 9793999813), (9630475767, 9622914022), (9480997857, 9474378174),
     (9349252339, 9343375665), (9231651807, 9226375291), (9125583062, 9120800859)]⟩,
  ⟨100962249, 18422534295, 10318920938332, 113238928,
    [(12399793288, 12260224531), (11309252457, 11244069731), (10716347267, 10674833727),
     (10314622847, 10284531488), (10013421363, 9989993279), (9773862665, 9754774739),
     (9575795480, 9559746939), (9407469227, 9393661302), (9261452678, 9249361086),
     (9132757904, 9122020729)]⟩,
  ⟨101313617, 16594127523, 2575890789637, 341472508,
    [(12057257961, 11823189900), (10996842532, 10885643747), (10420315919, 10349064373),
     (10029688846, 9977880645), (9736807835, 9696395314), (9503866773, 9470898898),
     (9311271051, 9283527301), (9147594689, 9123707923)]⟩,
  ⟨102342400, 13873316886, 312621676565, 1362268697,
    [(11428145165, 10956181240), (10423059142, 10188562189), (9876614018, 9723787961),
     (9506368734, 9394250160), (9228769405, 9140829352)]⟩,
  ⟨102044327, 15213552790, 636581651358, 1010362597,
    [(11637772226, 11314777264), (10614249858, 10458133223), (10057781262, 9957110773),
     (9680744550, 9607303159), (9398053202, 9340649808), (9173216425, 9126323566)]⟩,
  ⟨103834533, 13783461687, 150703465477, 2786398345,
    [(11101309709, 10667074013), (10124968312, 9910164823), (9594151064, 9454402020),
     (9234494487, 9132064719)]⟩,
  ⟨104158319, 16560468709, 313002226486, 3045569394,
    [(11328148345, 11135517572), (10331856874, 10240802035), (9790193170, 9731954382),
     (9423187550, 9380880562), (9148017230, 9115034780)]⟩,
  ⟨110450787, 12160447198, 29345196109, 6715654817,
    [(10351948037, 9780833808), (9441511730, 9149806983)]⟩,
  ⟨110059170, 13783461687, 69671628136, 6260975982,
    [(10685154177, 10306346083), (9745412954, 9559414453), (9234494487, 9113834810)]⟩,
  ⟨116034816, 16560468709, 150820735037, 9381578520,
    [(10997350492, 10814736926), (10030152131, 9943904312), (9504305770, 9449158023),
     (9148017230, 9107961844)]⟩])

def column16 : ℕ × List Cell := (10, [
  ⟨100320089, 16689215528, 328708414286561, 4702533,
    [(11706105508, 11688853098), (11089053167, 11080840087), (10743290916, 10737977226),
     (10504526894, 10500626875), (10322987526, 10319919861), (10176990467, 10174469373),
     (10055163801, 10053028211), (9950812176, 9948962589), (9859666790, 9858037539),
     (9778842112, 9777387641), (9706298220, 9704985660), (9640540852, 9639345730),
     (9580443406, 9579347022), (9525135914, 9524123664), (9473932901, 9472993166)]⟩,
  ⟨100347014, 16147781259, 164390308219366, 8078191,
    [(11643859039, 11620216346), (11030087834, 11018811091), (10686164152, 10678863624),
     (10448669742, 10443309732), (10268095698, 10263878816), (10122874969, 10119408965),
     (10001696109, 9998759822), (9897899367, 9895356136), (9807238640, 9804998257),
     (9726843743, 9724843612), (9654685598, 9652880553), (9589277890, 9587634299),
     (9529500009, 9527992168), (9474486611, 9473094448)]⟩,
  ⟨100320226, 16800346475, 328708694478695, 5276730,
    [(11705999469, 11689094818), (11088952718, 11080906012), (10743193599, 10737987728),
     (10504431740, 10500610921), (10322894016, 10319888679), (10176898279, 10174428426),
     (10055072717, 10052980543), (9950722037, 9948910058), (9859577477, 9857981359),
     (9778753532, 9777328642), (9706210296, 9704924434), (9640453524, 9639282713),
     (9580356622, 9579282542), (9525049632, 9524057974), (9473847082, 9472926467)]⟩,
  ⟨100347280, 16266024245, 164390564372786, 9186474,
    [(11643682798, 11620608123), (11029920883, 11018916907), (10686002407, 10678878871),
     (10448511592, 10443281677), (10267940281, 10263825819), (10122721750, 10119339967),
     (10001544724, 9998679810), (9897749553, 9895268156), (9807090199, 9804904296),
     (9726696518, 9724745033), (9654539465, 9652778328), (9589132748, 9587529140),
     (9529355771, 9527884615), (9474343206, 9472984916)]⟩,
  ⟨100379536, 15738426192, 82213874768696, 15782567,
    [(11577404698, 11545973348), (10967136435, 10952109543), (10625175609, 10615439501),
     (10389036638, 10381885574), (10209493174, 10203865858), (10065101255, 10060475220),
     (9944613992, 9940694513), (9841409643, 9838014538), (9751266339, 9748275321),
     (9671330275, 9668659861), (9599583955, 9597173898), (9534549545, 9532354976),
     (9475112830, 9473099457)]⟩,
  ⟨100380007, 15856839327, 82214075858225, 17957546,
    [(11577154724, 11546401119), (10966899637, 10952199712), (10624946195, 10615422581),
     (10388812323, 10381817573), (10209272735, 10203768540), (10064883934, 10060359176),
     (9944399272, 9940565640), (9841197152, 9837876433), (9751055795, 9748130325),
     (9671121457, 9668509577), (9599376685, 9597019465), (9534343679, 9532197230),
     (9474908248, 9472939027)]⟩,
  ⟨100419483, 15342884773, 41115546444008, 30857656,
    [(11506279794, 11464677921), (10899760668, 10879809979), (10559900653, 10546960759),
     (10325212383, 10315703134), (10146771930, 10139286520), (10003267072, 9997112244),
     (9883520014, 9878304443), (9780949693, 9776431377), (9691360178, 9687379277),
     (9611915195, 9608360748), (9540609642, 9537401555), (9475974766, 9473053379)]⟩,
  ⟨100528968, 14324776902, 10279279312176, 86177776,
    [(11348792976, 11273477344), (10750575296, 10714083280), (10415366956, 10391614117),
     (10183890872, 10166403909), (10007892739, 9994112481), (9866352037, 9855013032),
     (9748243960, 9738630314), (9647077523, 9638745820), (9558714222, 9551371253),
     (9480356605, 9473798642)]⟩,
  ⟨100714574, 13470538418, 2564309421806, 270697519,
    [(11163317227, 11035324215), (10574876347, 10511843644), (10245146388, 10203880083),
     (10017453367, 9986982683), (9844331610, 9820276445), (9705104137, 9685286474),
     (9588926326, 9572109502), (9489413273, 9474829343)]⟩,
  ⟨101252288, 12123708181, 311419584860, 1165242838,
    [(10816914112, 10551858187), (10246732836, 10110492108), (9927234557, 9836586151),
     (9706606961, 9639101240), (9538857255, 9485284328)]⟩,
  ⟨101091360, 12799543997, 633611315299, 826450093,
    [(10933191935, 10753664327), (10356881421, 10267001592), (10033948654, 9974748720),
     (9810949392, 9767098901), (9641396439, 9606711729), (9505039060, 9476427075)]⟩,
  ⟨101978854, 12077456240, 150356219582, 2355033011,
    [(10633854582, 10387170018), (10073322741, 9947057625), (9759231476, 9675359201),
     (9542337660, 9479933323)]⟩,
  ⟨102034308, 13454459312, 311627504195, 2278616141,
    [(10761137800, 10653117333), (10193896605, 10140953852), (9876045786, 9841444814),
     (9656555833, 9631029425), (9489671112, 9469530114)]⟩,
  ⟨104851892, 11219417809, 29606054626, 5881885923,
    [(10205552463, 9870490906), (9667597288, 9490763183)]⟩,
  ⟨104416164, 12077456240, 69783286434, 4937899071,
    [(10397522725, 10179083101), (9849448412, 9738431074), (9542337660, 9468796778)]⟩,
  ⟨104483217, 13454459312, 150419104008, 5010746306,
    [(10575163678, 10471511835), (10017725553, 9966964326), (9705367836, 9672202044),
     (9489671112, 9465207064)]⟩,
  ⟨107900825, 14072821415, 150431915756, 7718559753,
    [(10566922997, 10492461210), (10009919255, 9973790735), (9697804942, 9674277256),
     (9482276299, 9464950798)]⟩])

def column17 : ℕ × List Cell := (3, [
  ⟨100091235, 11660865256, 327963923134166, 3226204,
    [(10483920771, 10479283030), (10314978800, 10312686277), (10217418938, 10215902598),
     (10148759226, 10147628699), (10095820509, 10094920368), (10052771481, 10052024320),
     (10016517288, 10015879026), (9985218178, 9984661347), (9957691596, 9957197933),
     (9933132537, 9932689288), (9910968349, 9910566259), (9890777217, 9890409358),
     (9872239504, 9871900557), (9855107238, 9854793032), (9839184206, 9838891407)]⟩,
  ⟨100098744, 11546061258, 163988506412164, 5676810,
    [(10467165278, 10460784711), (10298493311, 10295333544), (10201089370, 10198998129),
     (10132539390, 10130979758), (10079685281, 10078443250), (10036705054, 10035673981),
     (10000508803, 9999627931), (9969259715, 9968491176), (9941777127, 9941095737),
     (9917257318, 9916645488), (9895128553, 9894573517), (9874969691, 9874461893),
     (9856461604, 9855993706), (9839356720, 9838922965)]⟩,
  ⟨100091269, 11684105548, 327964001819147, 3595103,
    [(10483892281, 10479348042), (10314950769, 10312704683), (10217391172, 10215905596),
     (10148731646, 10147624074), (10095793074, 10094911218), (10052744163, 10052012184),
     (10016490068, 10015864779), (9985191043, 9984645531), (9957664536, 9957180910),
     (9933105543, 9932671307), (9910941415, 9910547502), (9890750339, 9890389961),
     (9872212675, 9871880622), (9855080457, 9854772641), (9839157468, 9838870624)]⟩,
  ⟨100098810, 11571360515, 163988578236889, 6406758,
    [(10467117748, 10460890516), (10298446548, 10295363204), (10201043049, 10199002497),
     (10132493380, 10130971593), (10079639511, 10078427639), (10036659479, 10035653452),
     (10000463392, 9999603925), (9969214447, 9968464587), (9941731983, 9941067157),
     (9917212285, 9916615331), (9895083621, 9894542081), (9874924850, 9874429401),
     (9856416848, 9855960329), (9839312041, 9838888836)]⟩,
  ⟨100107767, 11457461077, 81995907581276, 11273607,
    [(10449207763, 10440689138), (10280825171, 10276597185), (10183588337, 10180787997),
     (10115155962, 10113066695), (10062392529, 10060728337), (10019486039, 10018104296),
     (9983351887, 9982171300), (9952156410, 9951126292), (9924720971, 9923807606),
     (9900243228, 9899423062), (9878152427, 9877408364), (9858028150, 9857347388),
     (9839551816, 9838924525)]⟩,
  ⟨100107883, 11483254437, 81995963884358, 12725176,
    [(10449140079, 10440805182), (10280758577, 10276622568), (10183522373, 10180783129),
     (10115090441, 10113046823), (10062327350, 10060699551), (10019421138, 10018069629),
     (9983287219, 9982132476), (9952091945, 9951084384), (9924656683, 9923763324),
     (9900179099, 9899376901), (9878088441, 9877360681), (9857964295, 9857298450),
     (9839488080, 9838874537)]⟩,
  ⟨100118783, 11370304806, 40996765828257, 22392939,
    [(10429908036, 10418580641), (10261836447, 10256197920), (10164779210, 10161040890),
     (10096473229, 10093682754), (10043807251, 10041583841), (10000980010, 9999133586),
     (9964912597, 9963334749), (9933774739, 9932397842), (9906389973, 9905169029),
     (9881957440, 9880861006), (9859907441, 9858912689), (9839820334, 9838910168)]⟩,
  ⟨100148781, 11138491046, 10243895140678, 65751550,
    [(10386874927, 10366147137), (10219496790, 10209077610), (10122840005, 10115908755),
     (10054815850, 10049633136), (10002367168, 9998233380), (9959716629, 9956281356),
     (9923798028, 9920860981), (9892788642, 9890224694), (9865516864, 9863242657),
     (9841185139, 9839142375)]⟩,
  ⟨100198909, 10934916888, 2554022910292, 215276933,
    [(10335654419, 10299959787), (10169101669, 10150879393), (10072921524, 10060732545),
     (10005232815, 9996093025), (9953042772, 9945740281), (9910602555, 9904527024),
     (9874861078, 9869662399), (9844004608, 9839463498)]⟩,
  ⟨100342690, 10594748268, 310389682039, 1000076904,
    [(10238374577, 10162456129), (10073389433, 10033020240), (9978114542, 9950692827),
     (9911062923, 9890334100), (9859364096, 9842719443)]⟩,
  ⟨100298530, 10768577781, 631006878757, 679081768,
    [(10271268725, 10220377632), (10105753511, 10079363060), (10010172518, 9992417912),
     (9942905474, 9929552483), (9891040548, 9880352240), (9848864711, 9839961234)]⟩,
  ⟨100525930, 10582606354, 150089750556, 2005164989,
    [(10186083105, 10114610704), (10021940606, 9984087769), (9927152322, 9901480334),
     (9860443163, 9841053319)]⟩,
  ⟨100521595, 10930999512, 310447394602, 1743883165,
    [(10222507970, 10191615089), (10057778506, 10042079193), (9962651265, 9952167080),
     (9895703557, 9887848712), (9844084849, 9837812224)]⟩,
  ⟨101202430, 10351209452, 29879143207, 5237837750,
    [(10061227192, 9960969856), (9899096670, 9844424692)]⟩,
  ⟨101066481, 10582606354, 69927894136, 4053574865,
    [(10117633965, 10053391564), (9954594482, 9920800090), (9860443163, 9837583661)]⟩,
  ⟨100996532, 10930999512, 150106800856, 3554149910,
    [(10169184560, 10139179610), (10005314371, 9990077818), (9910683339, 9900510940),
     (9844084849, 9836464655)]⟩,
  ⟨101303720, 11079351808, 150110303694, 4432743363,
    [(10166806615, 10145260706), (10002974744, 9992129998), (9908365841, 9901148151),
     (9841782924, 9836384759)]⟩,
  ⟨107504784, 10582606354, 29853386428, 9172959733,
    [(10021940606, 9962909814), (9860443163, 9829535581)]⟩])

end Staged

end

end Part

/- Staged.Regularity -/
section Part

/-!
# Checking all segment constraints and both rates

The finite calculations use natural numbers after clearing positive
denominators. The rate certificate compares the fifth power of the
branch factor with a power of two, keeping the integers small.
-/

noncomputable section
namespace Staged

namespace Arithmetic

/-- Common denominators in the data table. -/
private abbrev Q : ℕ := 100000000
private abbrev C : ℕ := 100000
private abbrev H : ℕ := 10000000
private abbrev T : ℕ := 1000000

private def Check (x : Row) : Prop :=
  1 ≤ x.len ∧ x.len ≤ 64 ∧ 1 ≤ x.ar ∧ x.ar ≤ 10 ∧ 4*x.ar ≤ 3*2^x.len ∧
  0 < x.q ∧ 4*x.q ≤ Q ∧ 150000 ≤ x.c ∧ x.c ≤ 300000 ∧
  10300000 ≤ x.h ∧ x.h ≤ 20000000 ∧
  ((Q-x.q)*1414214*C^x.ar + x.q*x.c^x.ar*T)*C < x.c*Q*T*C^x.ar ∧
  H*(Q^2*x.len*H^x.ar + (Q-x.q)^2*H^x.ar + x.q^2*x.h^x.ar*x.len) +
      Q^2*x.len*H^x.ar ≤ x.h*Q^2*x.len*H^x.ar + H*x.q^2*x.len*H^x.ar ∧
  4*x.ar*x.q^2*(x.c^2)^(x.ar-1) ≤ 3*Q^2*(C^2)^(x.ar-1) ∧
  x.ar*2^x.len*x.q^2*x.h^(x.ar-1) ≤ Q^2*H^(x.ar-1) ∧ 2*x.ar*x.q ≤ Q

private instance (x : Row) : Decidable (Check x) := by unfold Check; infer_instance

private theorem passed : ∀ x ∈ rows, Check x := by decide +kernel

theorem ordinary {x : Row} (hx : x ∈ rows) : Ordinary x.toStage.step := by
  obtain ⟨hl,hl',hb,hb',hs,hq,hq',hc,hc',hh,hh',h1,h2,h3,h4,h5⟩ := passed x hx
  have hn : x.q ≤ Q := by omega
  have hL : (0:ℝ) < x.len := by exact_mod_cast hl
  have m1 := (Nat.cast_lt (α := ℝ)).mpr h1
  have m2 := (Nat.cast_le (α := ℝ)).mpr h2
  have m3 := (Nat.cast_le (α := ℝ)).mpr h3
  have m4 := (Nat.cast_le (α := ℝ)).mpr h4
  have m5 := (Nat.cast_le (α := ℝ)).mpr h5
  push_cast [Nat.cast_sub hn] at m1 m2 m3 m4 m5
  refine ⟨hl,hl',hb,hb',hs,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [Row.toStage, theta, second]
  · positivity
  · have := (Nat.cast_le (α := ℝ)).mpr hq'
    norm_num [Q] at this
    linarith
  · have := (Nat.cast_le (α := ℝ)).mpr hc
    push_cast at this
    linarith
  · have := (Nat.cast_le (α := ℝ)).mpr hc'
    push_cast at this
    linarith
  · have := (Nat.cast_le (α := ℝ)).mpr hh
    push_cast at this
    linarith
  · have := (Nat.cast_le (α := ℝ)).mpr hh'
    push_cast at this
    linarith
  · simp only [div_pow]
    field_simp
    linarith only [m1]
  · simp only [div_pow]
    field_simp
    linarith only [m2]
  · simp only [div_pow]
    field_simp
    linarith only [m3]
  · simp only [div_pow]
    field_simp
    linarith only [m4]
  · linarith only [m5]

end Arithmetic

theorem schedule_legal : Legal schedule := by
  intro d hd
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
  exact Arithmetic.ordinary hx

private theorem fifth : (2:ℕ)^3533 < growth schedule ^ 5 := by decide +kernel

private theorem compare_fifth (a k b : ℕ) (h : lengthRate schedule * a < 3533*k)
    (hb : 5*k = b) :
    ((2:ℕ) ^ lengthRate schedule)^a < growth schedule ^ b := by
  calc
    _ < ((2:ℕ)^3533)^k := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) h
    _ ≤ (growth schedule ^ 5)^k := Nat.pow_le_pow_left fifth.le _
    _ = _ := by rw [← pow_mul, hb]

theorem schedule_rates : Rates schedule where
  pos := by decide +kernel
  gain := compare_fifth 251 200 1000 (by decide +kernel) rfl
  room := by decide +kernel

/-- The same table gives a strict gain above 0.2511. -/
theorem schedule_gain : ((2 : ℕ) ^ lengthRate schedule)^2511 < growth schedule ^ 10000 :=
  compare_fifth 2511 2000 10000 (by decide +kernel) rfl

end Staged

end

end Part

/- Staged.TwoPoint -/
section Part

/-!
# The two-point extremal law

For a nonnegative random variable of mean one and second moment at most
m, a mixture concentrated at zero and m bounds negative moments after a
positive shift. Differentiate in the coefficient q. The derivative
compares expectations with weights Y, for which the first moment is at
most m. A supporting line to the negative power proves the comparison.
-/

noncomputable section
namespace Staged
open Finset Real
open scoped BigOperators

namespace TwoPoint

theorem tangent {x y p : ℝ} (hx : 0 < x) (hy : 0 < y) (hp : p ≤ 0) :
    y^p + (p*y^p/y)*(x-y) ≤ x^p := by
  have h := mul_le_mul_of_nonpos_right (log_le_sub_one_of_pos (div_pos hx hy)) hp
  rw [log_div hx.ne' hy.ne'] at h
  have he := add_one_le_exp ((log x - log y)*p)
  rw [sub_mul, exp_sub, ← rpow_def_of_pos hx, ← rpow_def_of_pos hy] at he
  have hl : (x/y-1)*p+1 ≤ x^p/y^p := by linarith
  refine le_trans (le_of_eq ?_) ((le_div_iff₀ (rpow_pos_of_pos hy p)).mp hl)
  field_simp
  ring

theorem weighted {A : Type} [Fintype A] {u t m p : ℝ}
    (hu : 0 < u) (ht : 0 ≤ t) (hm : 1 ≤ m) (hp : p ≤ 0)
    (Y : A → ℝ) (hn : ∀ a, 0 ≤ Y a)
    (h1 : (𝔼 a, Y a) = 1) (h2 : (𝔼 a, Y a ^ 2) ≤ m) :
    (u+t*m)^p ≤ 𝔼 a, Y a * (u+t*Y a)^p := by
  let b := u+t*m
  let slope := (p*b^p/b)*t
  have hb : 0 < b := add_pos_of_pos_of_nonneg hu (mul_nonneg ht (by linarith))
  have hs : slope ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hp (rpow_pos_of_pos hb _).le) hb.le) ht
  have h (a : A) : Y a * b^p + (Y a ^ 2 - m*Y a)*slope ≤ Y a * (u+t*Y a)^p := by
    have h' := mul_le_mul_of_nonneg_left
      (tangent (add_pos_of_pos_of_nonneg hu (mul_nonneg ht (hn a))) hb hp) (hn a)
    refine le_trans (le_of_eq ?_) h'
    unfold slope b
    ring
  have he := expect_le_expect (s := univ) (fun a _ => h a)
  rw [expect_add_distrib, ← expect_mul, ← expect_mul, expect_sub_distrib,
    ← mul_expect, h1, one_mul, mul_one] at he
  exact (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h2) hs)).trans he

theorem power_deriv {u t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) (p y : ℝ) (hy : 0 ≤ y) :
    HasDerivAt (fun x => (u + x*y)^p) (p * (y*(u+t*y)^(p-1))) t := by
  have h := ((hasDerivAt_id' t).mul_const y).const_add u
  have hp := h.rpow_const (p := p) (Or.inl (ne_of_gt
    (add_pos_of_pos_of_nonneg hu (mul_nonneg ht hy))))
  convert hp using 1
  ring

theorem mean_deriv {A : Type} [Fintype A] {u t : ℝ} (hu : 0 < u) (ht : 0 ≤ t)
    (p : ℝ) (Y : A → ℝ) (hn : ∀ a, 0 ≤ Y a) :
    HasDerivAt (fun x => 𝔼 a, (u + x*Y a)^p)
      (p * (𝔼 a, Y a * (u+t*Y a)^(p-1))) t := by
  simp only [Fintype.expect_eq_sum_div_card, ← mul_div_assoc, Finset.mul_sum]
  exact (HasDerivAt.fun_sum (u := univ) (fun i _ =>
    power_deriv hu ht p (Y i) (hn i))).div_const _

end TwoPoint

lemma twoPoint {A : Type} [Fintype A] [Nonempty A] {u q m ν : ℝ}
    (hu : 0 < u) (hq : 0 < q) (hm : 1 ≤ m) (hν : ν ∈ Set.Ioc (0:ℝ) 1)
    (Y : A → ℝ) (hn : ∀ a, 0 ≤ Y a) (h1 : (𝔼 a, Y a) = 1)
    (h2 : (𝔼 a, Y a ^ 2) ≤ m) :
    (𝔼 a, (u + q * Y a) ^ (-ν)) ≤ (1-1/m) * u ^ (-ν) + (1/m) * (u + q*m)^(-ν) := by
  let f (x : ℝ) := (1/m) * (u + x*m)^(-ν) - (𝔼 a, (u+x*Y a)^(-ν))
  let g (x : ℝ) := (-ν)*(u+x*m)^(-ν-1) - (-ν)*(𝔼 a, Y a * (u+x*Y a)^(-ν-1))
  have hm' : 0 < m := by linarith
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f (g x) x := by
    have h := (TwoPoint.power_deriv hu hx (-ν) m hm'.le).const_mul (1/m)
    rw [show 1/m * (-ν*(m*(u+x*m)^(-ν-1))) = -ν*(u+x*m)^(-ν-1) by field_simp] at h
    exact h.sub (TwoPoint.mean_deriv hu hx _ _ hn)
  have hg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ g x := by
    have hn' := hν.1
    exact sub_nonneg.mpr (mul_le_mul_of_nonpos_left
      (TwoPoint.weighted hu hx hm (by linarith : -ν-1 ≤ 0) Y hn h1 h2) (by linarith))
  have hmon : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hg x (interior_subset hx))
  have he := hmon (show (0:ℝ) ∈ Set.Ici 0 from Set.self_mem_Ici) hq.le hq.le
  simp only [f, zero_mul, add_zero, Fintype.expect_const] at he
  linarith

end Staged

end

end Part

/- Staged.Off -/
section Part

/-!
# Bounding the inverse moment at a nonzero segment

The continuation is a product of independent densities, each of mean
one. The two-point comparison uses only its first two moments.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

variable {s : Step} {ss : Seq} {t : ℕ} {P : Plan t}

def term (s : Step) (ν x : ℝ) : ℝ :=
  let m := s.moment ^ s.ar
  (1-1/m) * ((1-s.q)*x)^(-ν) + (1/m) * ((1-s.q)*x + s.q*m)^(-ν)

lemma phi_prod_sq (v : Valid ss) (law : Law P ss) (δ : F)
    (h : moment ss ≤ s.moment) :
    (𝔼 z : Branch s → Word ss, (∏ i, phi P δ (z i))^2) ≤ s.moment ^ s.ar := by
  simp only [← prod_pow, Tree.avg_pi (fun (_ : Branch s) (w : Word ss) => phi P δ w ^ 2),
    prod_const, card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (Tree.avg_nonneg fun _ => sq_nonneg _) ((phi_sq v law δ).trans h) _

lemma term_bound (v : Valid (s :: ss)) (law : Law P (s :: ss))
    (h : moment ss ≤ s.moment) {ν : ℝ} (hν : ν ∈ Set.Ioc (0:ℝ) 1)
    (x : Segment s) (hx : x ≠ 0) :
    (𝔼 z : Branch s → Word ss, (phi P 1 (ss:=s::ss) (x,z))^(-ν)) ≤ term s ν (mismatch x) := by
  let δ := inherit 1 x
  let Y (z : Branch s → Word ss) := ∏ i, phi P δ (z i)
  have h1 : (𝔼 z, Y z) = 1 := by
    unfold Y
    rw [Tree.avg_pi (fun (_ : Branch s) (w : Word ss) => phi P δ w)]
    simp [phi_avg v.tail law.tail]
  refine Eq.trans_le ?_ (twoPoint
    (show 0 < (1-s.q)*mismatch x by linarith [mismatch_price hx v.head])
    v.head.q_pos (one_le_pow₀ (by linarith [v.head.moment_min] : 1 ≤ s.moment)) hν
    Y (fun z => prod_nonneg fun i _ => phi_nn law.tail _ _) h1
    (phi_prod_sq v.tail law.tail δ h))
  exact Tree.avg_congr fun z =>
    congrArg (fun y : ℝ => y^(-ν)) (phi_cons law 1 (x,z))

lemma off_eq (s : Step) (h : 1 ≤ s.len) (ν : ℝ) :
    (𝔼 x : Segment s, if mismatch x = 0 then 0 else term s ν (mismatch x)) =
      off s ν / 2^s.len := by
  rw [expect_mismatch_fun s (fun y => if y = 0 then 0 else term s ν y),sum_range_succ']
  have hl : (0:ℝ) < s.len := by exact_mod_cast h
  simp only [Nat.cast_zero, mul_zero, zero_div, ite_true, add_zero]
  congr 1
  unfold off
  apply sum_congr rfl
  intro i _
  rw [if_neg (by positivity : 2 * ((↑(i+1) : ℝ)) / s.len ≠ 0)]
  push_cast
  rfl

lemma nonzero_bound (v : Valid (s :: ss)) (law : Law P (s :: ss))
    (h : moment ss ≤ s.moment) {ν : ℝ} (hν : ν ∈ Set.Ioc (0:ℝ) 1) :
    nonzeroMoment P s ss ν ≤ off s ν / 2^s.len := by
  rw [← off_eq s v.head.len_pos]
  refine Tree.avg_le fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  have hm : mismatch x ≠ 0 := by
    intro he
    have := mismatch_min hx
    norm_num [he] at this
  rw [if_neg hx, if_neg hm]
  exact term_bound v law h hν _ hx

lemma invMoment_bound (v : Valid (s :: ss)) (law : Law P (s :: ss))
    (h : moment ss ≤ s.moment) {ν A : ℝ} (hν : ν ∈ Set.Ioc (0:ℝ) 1)
    (ha : Fixed s ν A) {k : ℕ} (hk : invMoment P ss ν k ≤ A) :
    invMoment P (s :: ss) ν (k+1) ≤ A := by
  rw [invMoment_step v law]
  refine le_trans ?_ ha.self
  rw [add_div]
  exact add_le_add (nonzero_bound v law h hν) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (invMoment_nn law.tail _ _) hk _)
      (Real.rpow_nonneg v.head.q_pos.le _)) (by positivity))

end Staged

end

end Part

/- Staged.ResetMean -/
section Part

/-!
# An elementary estimate for the reset segment

For four or more mismatches the reciprocal is bounded by two shifted
binomial coefficients. Their full sums are powers of two. A single
uniform allowance per summand covers the few small mismatch counts,
including the zero segment.
-/

noncomputable section
namespace Staged.Reset
open Disclosure Finset
open scoped BigOperators Classical

def majorant (y : ℝ) : ℝ := if y = 0 then 64 / reset.q else ((1-reset.q)*y)⁻¹

private lemma shift (n i : ℕ) :
    ((n+1).choose (i+1) : ℝ) = (n.choose i : ℝ) * (n+1) / (i+1) := by
  rw [eq_div_iff (by positivity)]
  exact_mod_cast (Nat.choose_succ_right_eq (n+1) i).trans (Nat.choose_mul_succ_eq n i).symm

private lemma shift_sum (m : ℕ) :
    (∑ i ∈ range 65, ((64+m).choose (i+m) : ℝ)) ≤ 2 ^ (64+m) := by
  have h : (∑ i ∈ range 65, (64+m).choose (i+m)) ≤ 2 ^ (64+m) := by
    rw [← Nat.sum_range_choose, show 64 + m + 1 = m + 65 by omega, sum_range_add]
    simpa only [add_comm m] using Nat.le_add_left
      (∑ i ∈ range 65, (64+m).choose (m+i)) (∑ i ∈ range m, (64+m).choose i)
  exact_mod_cast h

private lemma reciprocal {x : ℝ} (h : 4 ≤ x) :
    1/x ≤ 1/(x+1) + (3/2)/((x+1)*(x+2)) := by
  have hx : 0 < x := by linarith
  field_simp
  linarith

private def a : ℝ := 32 / (1-reset.q)

private lemma majorant_at {i : ℕ} (hi : 0 < i) :
    majorant (2 * i / 64) = a * (1/i) := by
  have h : (0:ℝ) < i := by exact_mod_cast hi
  have hq : 0 < 1 - reset.q := by norm_num [reset]
  rw [majorant, if_neg (by positivity), a]
  field_simp
  norm_num

private lemma summand (i : ℕ) :
    (Nat.choose 64 i : ℝ) * majorant (2*i/64) ≤
      64 / reset.q + (a/65 * Nat.choose 65 (i+1) + (a*(3/2)/(65*66)) * Nat.choose 66 (i+2)) := by
  have hq : 0 < reset.q := by norm_num [reset]
  have ha : 0 ≤ a := by norm_num [a,reset]
  have ha' : a ≤ 64 := by norm_num [a,reset]
  by_cases hi : i = 0
  · subst i
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, mul_zero, zero_div,
      majorant, if_pos rfl]
    exact le_add_of_nonneg_right (by positivity)
  rw [majorant_at (Nat.pos_of_ne_zero hi)]
  rcases le_or_gt 4 i with h|h
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hh := reciprocal (show 4 ≤ (i:ℝ) by exact_mod_cast h)
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh ha)
      (Nat.cast_nonneg _)) ?_
    have h65 : (Nat.choose 65 (i+1):ℝ) =
        (Nat.choose 64 i:ℝ) * 65 / (i+1) := by
      simpa only [Nat.cast_ofNat, show (64:ℝ)+1=65 by norm_num] using shift 64 i
    have h66 : (Nat.choose 66 (i+2):ℝ) =
        (Nat.choose 65 (i+1):ℝ) * 66 / (i+2) := by
      simpa only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, show (65:ℝ)+1=66 by norm_num,
        add_assoc, show (1:ℝ)+1=2 by norm_num] using shift 65 (i+1)
    rw [h66, h65]
    exact le_of_eq (by field_simp)
  · refine le_trans ?_ (le_add_of_nonneg_right
      (add_nonneg (mul_nonneg (div_nonneg ha (by norm_num)) (Nat.cast_nonneg _))
        (mul_nonneg (div_nonneg (mul_nonneg ha (by norm_num)) (by norm_num))
          (Nat.cast_nonneg _))))
    have hb : (Nat.choose 64 i:ℝ) ≤ 64 ^ 3 := by
      exact_mod_cast (Nat.choose_le_pow 64 i).trans
        (Nat.pow_le_pow_right (by decide) (by omega : i ≤ 3))
    have hx : (1:ℝ) ≤ i := by exact_mod_cast Nat.pos_of_ne_zero hi
    have hc : (1:ℝ)/i ≤ 1 := (div_le_one (by linarith)).mpr hx
    refine le_trans (mul_le_mul hb (mul_le_mul ha' hc (by positivity) (by norm_num))
      (by positivity) (by positivity)) ?_
    norm_num [reset]

lemma mean : (𝔼 x : Segment reset, majorant (mismatch x)) ≤ 1.03 := by
  rw [expect_mismatch_fun reset majorant]
  change (∑ i ∈ range 65, (Nat.choose 64 i : ℝ) * majorant (2*i/↑(64:ℕ))) / 2^64 ≤ _
  rw [Nat.cast_ofNat]
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum (fun i _ => summand i))
    (by positivity)) ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← mul_sum]
  have ha : 0 ≤ a := by norm_num [a,reset]
  refine le_trans (div_le_div_of_nonneg_right
    (add_le_add_right (add_le_add (mul_le_mul_of_nonneg_left (shift_sum 1) (by positivity))
      (mul_le_mul_of_nonneg_left (shift_sum 2) (by positivity))) _) (by positivity)) ?_
  norm_num [a,reset]

end Staged.Reset

end

end Part

/- Staged.Reset -/
section Part

/-!
# Resetting the inverse moment

A unary segment of length 64 has enough nonzero positions to bound
the reciprocal by a function of its own bits. On the zero segment we
use the incoming moment estimate. Concavity then reduces every power
up to one to a single first-moment inequality.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

variable {ss : Seq} {t : ℕ} {P : Plan t} {ν : ℝ}

namespace Reset

lemma concave_average {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hν : ν ∈ Set.Ioc (0:ℝ) 1) :
    (𝔼 a, (f a)^ν) ≤ (𝔼 a, f a)^ν := by
  have hn : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hw : (∑ _ : A, (Fintype.card A : ℝ)⁻¹) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  simpa only [smul_eq_mul, ← mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul] using
    (Real.concaveOn_rpow hν.1.le hν.2).le_map_sum (fun _ _ => by positivity) hw
      (p := f) (fun a _ => hf a)

lemma power_mean (hν : ν ∈ Set.Ioc (0:ℝ) 1) :
    (𝔼 x : Segment reset, majorant (mismatch x) ^ ν) ≤ (1.03:ℝ)^ν := by
  have hq : 0 < reset.q := by norm_num [reset]
  have hq' : 0 < 1-reset.q := by norm_num [reset]
  have hn (x : Segment reset) : 0 ≤ majorant (mismatch x) := by
    have := mismatch_nonneg x
    unfold majorant
    split <;> positivity
  exact (concave_average _ hn hν).trans
    (Real.rpow_le_rpow (Tree.avg_nonneg hn) mean hν.1.le)

lemma nonzero (v : Valid (reset :: ss)) (law : Law P (reset :: ss))
    (hν : ν ∈ Set.Ioc (0:ℝ) 1) (x : Segment reset) (hx : x ≠ 0)
    (z : Branch reset → Word ss) :
    (phi P 1 (ss := reset :: ss) (x,z))^(-ν) ≤ majorant (mismatch x) ^ ν := by
  have hb : 0 < (1-reset.q)*mismatch x :=
    lt_of_lt_of_le (by norm_num) (mismatch_price hx v.head)
  have hc : mismatch x ≠ 0 := by intro h; rw [h, mul_zero] at hb; exact lt_irrefl _ hb
  rw [majorant, if_neg hc, Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]
  refine Real.rpow_le_rpow_of_nonpos hb ?_ (neg_nonpos.mpr hν.1.le)
  exact (le_add_of_nonneg_right (mul_nonneg v.head.q_pos.le
    (prod_nonneg fun _ _ => phi_nn law.tail _ _))).trans_eq
    (phi_cons law 1 (x,z)).symm

end Reset

lemma invMoment_reset (v : Valid (reset :: ss)) (law : Law P (reset :: ss))
    (hν : ν ∈ Set.Ioc (0:ℝ) 1) {k : ℕ} (h : invMoment P ss ν k ≤ (64:ℝ)^ν) :
    invMoment P (reset :: ss) ν (k+1) ≤ (1.03:ℝ)^ν := by
  have hq := v.head.q_pos
  rw [invMoment_step v law, show reset.ar = 1 by rfl, pow_one]
  let y := reset.q^(-ν) * invMoment P ss ν k
  have he : y / (2 : ℝ)^reset.len =
      𝔼 x : Segment reset, if x = 0 then y else 0 := by
    rw [Fintype.expect_eq_sum_div_card,card_bits]
    simp
  rw [show reset.q^(-ν) * invMoment P ss ν k = y by rfl, he,
    nonzeroMoment, ← expect_add_distrib]
  refine le_trans (Tree.avg_le fun x => ?_) (Reset.power_mean hν)
  by_cases hx : x = 0
  · rw [if_pos hx, if_pos hx, zero_add, hx, mismatch_zero, Reset.majorant,
      if_pos rfl, Real.div_rpow (by norm_num) hq.le]
    refine le_trans (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hq.le (-ν))) ?_
    rw [Real.rpow_neg hq.le, div_eq_inv_mul]
  · rw [if_neg hx, if_neg hx, add_zero]
    exact avg_bound fun z => Reset.nonzero v law hν x hx z

end Staged

end

end Part

/- Staged.Propagation -/
section Part

/-!
# Propagating the inverse moment through a schedule

At an ordinary step a fixed point controls the larger cutoff. The
difference between the two cutoffs then contracts by the factor in
the certificate. Each reset restores a small moment without increasing
the difference.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

variable {s : Step} {ss : Seq} {ds : Schedule} {t : ℕ} {P : Plan t}
  {ν A F' : ℝ} {k l : ℕ}

lemma Law.drop_prefix (pre : Seq) (h : Law P (pre ++ ss)) : Law P ss := by
  induction pre with
  | nil => exact h
  | cons s pre ih => exact ih h.tail

lemma repeat_moment_le (o : Ordinary s) (n : ℕ) (ss : Seq) :
    moment (List.replicate n s ++ reset :: ss) ≤ s.moment := by
  cases n with
  | zero => exact o.moment_min
  | succ n => simp [List.replicate_succ, moment]

lemma reset_factor (hν : ν ∈ Set.Ioc (0:ℝ) 1) (a : ℝ) :
    factor reset ν a ≤ 1 := by
  have hq : 0 < reset.q := by norm_num [reset]
  have hq' : reset.q ≤ 1 := by norm_num [reset]
  have he := Real.rpow_le_rpow_of_exponent_ge hq hq' (show -ν ≥ -1 by linarith [hν.2])
  rw [Real.rpow_neg_one] at he
  unfold factor
  rw [show reset.ar = 1 by rfl]
  simp only [Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
  rw [div_le_iff₀ (by positivity)]
  exact he.trans (by norm_num [reset])

/-- Iterate one fixed point, keeping the reset and its continuation fixed. -/
lemma repeat_delta (v : Valid ss) (o : Ordinary s) (n : ℕ)
    (law : Law P (List.replicate n s ++ reset :: ss))
    (hν : ν ∈ Set.Ioc (0:ℝ) 1) (ha : Fixed s ν A) (hf : factor s ν A ≤ F')
    (hkl : k ≤ l) (h : invMoment P (reset :: ss) ν l ≤ A) :
    let xs := List.replicate n s ++ reset :: ss
    invMoment P xs ν (n+l) ≤ A ∧
    invMoment P xs ν (n+l) - invMoment P xs ν (n+k) ≤
      F'^n * (invMoment P (reset :: ss) ν l - invMoment P (reset :: ss) ν k) := by
  have hf' := (factor_nn o ν ha.pos.le).trans hf
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append] at law
    obtain ⟨hl,hd⟩ := ih law.tail
    have hv := valid_repeat o (n+1) v
    rw [List.replicate_succ, List.cons_append] at hv
    simp only [List.replicate_succ, List.cons_append, Nat.succ_add]
    refine ⟨invMoment_bound hv law (repeat_moment_le o n ss) hν ha hl, ?_⟩
    refine (invMoment_delta hv law ν (Nat.add_le_add_left hkl n) hl).trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul hf hd (sub_nonneg.mpr (invMoment_mono law.tail ν
      (Nat.add_le_add_left hkl n))) hf'

lemma stage_delta (v : Valid ss) {d : Stage} (o : Ordinary d.step) (n : ℕ)
    (law : Law P (d.run n ++ ss)) (hν : ν ∈ Set.Ioc (0:ℝ) 1)
    (ha : Fixed d.step ν A) (hf : factor d.step ν A ≤ F')
    (hkl : k ≤ l) (h : invMoment P ss ν l ≤ (64:ℝ)^ν) :
    let xs := d.run n ++ ss
    let m := (d.run n).length
    invMoment P xs ν (m+l) ≤ (64:ℝ)^ν ∧
    invMoment P xs ν (m+l) - invMoment P xs ν (m+k) ≤
      (F'^d.copies)^n * (invMoment P ss ν l - invMoment P ss ν k) := by
  rw [Stage.run, List.append_assoc, List.singleton_append] at law
  have hr' := law.drop_prefix (List.replicate (d.copies*n) d.step)
  have hv := valid_reset v
  have hh := invMoment_reset hv hr' hν h
  have ht := repeat_delta v o (d.copies*n) law hν ha hf
    (Nat.succ_le_succ hkl) (hh.trans ha.lower)
  simp only [Stage.run, List.append_assoc, List.singleton_append, List.length_append,
    List.length_replicate, List.length_singleton, Nat.add_assoc,
    Nat.one_add, ← pow_mul] at *
  refine ⟨ht.1.trans ha.upper, ht.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ((factor_nn o ν ha.pos.le).trans hf) _)
  exact (invMoment_delta hv hr' ν hkl h).trans (mul_le_of_le_one_left
    (sub_nonneg.mpr (invMoment_mono hr'.tail ν hkl)) (reset_factor hν _))

lemma valid_append (hl : Legal ds) (v : Valid ss) (n : ℕ) : Valid (runs ds n ++ ss) := by
  induction ds with
  | nil => exact v
  | cons d ds ih =>
    rw [runs_cons, List.append_assoc, Stage.run, List.append_assoc, List.singleton_append]
    exact valid_repeat (hl d (by simp)) _ (ih (fun d hd => hl d (by simp [hd])))

lemma column_delta {r : ℝ} (hc : Column ν ds r)
    (hl : Legal ds) (v : Valid ss) (n : ℕ) (law : Law P (runs ds n ++ ss))
    (hν : ν ∈ Set.Ioc (0:ℝ) 1) (hkl : k ≤ l) (h : invMoment P ss ν l ≤ (64:ℝ)^ν) :
    let xs := runs ds n ++ ss
    let m := (runs ds n).length
    invMoment P xs ν (m+l) ≤ (64:ℝ)^ν ∧
    invMoment P xs ν (m+l) - invMoment P xs ν (m+k) ≤
      r^n * (invMoment P ss ν l - invMoment P ss ν k) := by
  induction hc with
  | nil => simpa using h
  | @cons ds d a f r ha hf _ ih =>
    rw [runs_cons, List.append_assoc] at law
    have o : Ordinary d.step := hl d (by simp)
    have hl' : Legal ds := fun d hd => hl d (by simp [hd])
    have hv := valid_append hl' v n
    obtain ⟨h1,h2⟩ := ih hl' (law.drop_prefix _)
    have ht := stage_delta hv o n law hν ha hf
      (Nat.add_le_add_left hkl (runs ds n).length) h1
    simp only [runs_cons,List.append_assoc,List.length_append,Nat.add_assoc,mul_pow,mul_assoc]
    exact ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_left h2
      (pow_nonneg (pow_nonneg ((factor_nn o ν ha.pos.le).trans hf) _) _))⟩

end Staged

end

end Part

/- Staged.Slices -/
section Part

/-!
# Differences between consecutive cutoffs

Divide the words according to the first stage where no all-zero
path survives. Assign all words left at the end to the final stage.
The inverse exponent used for each difference is the corresponding
column of the certificate.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

variable {ss : Seq} {ds : Schedule} {t : ℕ} {P : Plan t} {ν r : ℝ}

def endBit : Schedule → ℕ
  | [] => 1
  | _ :: _ => 0

def cutoff (pre rest : Schedule) (n : ℕ) := (runs pre n).length + endBit rest

lemma runs_append (pre rest : Schedule) (n : ℕ) :
    runs (pre ++ rest) n = runs pre n ++ runs rest n := by simp [runs]

lemma cutoff_step (pre : Schedule) (d : Stage) (rest : Schedule) (n : ℕ) :
    cutoff (pre++[d]) rest n =
      (runs pre n).length + ((d.run n).length + endBit rest) := by
  simp [cutoff,runs_append,add_assoc]

lemma final_mass (n : ℕ) (hν : 0 < ν)
    (law : Law P (runs ds n)) :
    invMoment P (runs ds n) ν (endBit ds) ≤ (64:ℝ)^ν := by
  cases ds with
  | nil => exact invMoment_nil law hν _
  | cons d ds => rw [endBit, invMoment_zero]; positivity

lemma slice_estimate (hl : Legal ds) (hc : Certificate ds) (n : ℕ)
    (law : Law P (runs ds n)) (pre : Schedule) (d : Stage) (rest : Schedule)
    (he : ds = pre ++ d :: rest) :
    ∃ ν ∈ Set.Icc (1/128:ℝ) 1,
      invMoment P (runs ds n) ν (cutoff (pre++[d]) rest n) -
      invMoment P (runs ds n) ν (cutoff pre (d::rest) n) ≤
      ((ratio ds) ^ (1-ν))^n * (64:ℝ)^ν := by
  obtain ⟨ν,A,R,hν,ha,hpre,hR⟩ := hc pre d rest he
  refine ⟨ν,hν,?_⟩
  have hn : ν ∈ Set.Ioc (0:ℝ) 1 := ⟨by linarith [hν.1],hν.2⟩
  have hp : Legal pre := fun u hu => hl u (by rw [he]; simp [hu])
  have ht : Legal (d::rest) := fun u hu => hl u (by rw [he]; exact List.mem_append_right _ hu)
  have ht' : Legal rest := fun u hu => ht u (by simp [hu])
  rw [he, runs_append] at law ⊢
  have hlaw := law.drop_prefix (runs pre n)
  have hb : invMoment P (runs (d :: rest) n) ν ((d.run n).length + endBit rest) ≤
      (64:ℝ)^ν := by
    rw [runs_cons] at hlaw ⊢
    exact (stage_delta (ht'.valid n) (ht d (by simp)) n hlaw hn ha le_rfl (Nat.zero_le _)
      (final_mass n hn.1 (hlaw.drop_prefix _))).1
  have h := (column_delta hpre hp (ht.valid n) n law hn (Nat.zero_le _) hb).2
  rw [cutoff_step]
  refine h.trans ?_
  rw [invMoment_zero,sub_zero,← he]
  exact mul_le_mul (pow_le_pow_left₀ (hpre.nonneg hp) hR _) hb
    (invMoment_nn hlaw _ _) (pow_nonneg ((hpre.nonneg hp).trans hR) _)

def truncated (P : Plan t) (ss : Seq) (r : ℝ) (k : ℕ) : ℝ :=
  𝔼 w : Word ss, if Closed k w then (phi P 1 w + r)⁻¹ else 0

private lemma interpolate {x : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hν : ν ∈ Set.Ioc (0:ℝ) 1) :
    (x+r)⁻¹ ≤ r ^ (ν-1) * x ^ (-ν) := by
  calc
    _ = (x+r)^(ν-1) * (x+r)^(-ν) := by
      rw [← Real.rpow_add (by positivity),show ν-1 + -ν = -1 by ring,Real.rpow_neg_one]
    _ ≤ _ := mul_le_mul
      (Real.rpow_le_rpow_of_nonpos hr (by linarith) (by linarith [hν.2]))
      (Real.rpow_le_rpow_of_nonpos hx (by linarith) (by linarith [hν.1]))
      (by positivity) (by positivity)

lemma truncated_delta (v : Valid ss) (law : Law P ss) {k l : ℕ}
    (hkl : k ≤ l) (hr : 0 < r) (hν : ν ∈ Set.Ioc (0:ℝ) 1) :
    truncated P ss r l - truncated P ss r k ≤
      r^(ν-1) * (invMoment P ss ν l - invMoment P ss ν k) := by
  unfold truncated invMoment restricted
  rw [← expect_sub_distrib, ← expect_sub_distrib, mul_expect]
  apply Tree.avg_le
  intro w
  by_cases hk : Closed k w
  · simp [hk,closed_mono hkl w hk]
  by_cases hl : Closed l w
  · simp only [hk,hl,ite_true,ite_false,sub_zero]
    exact interpolate (phi_pos v law w) hr hν
  · simp [hk,hl]

lemma telescope (P : Plan t) (ds : Schedule) (hd : ds ≠ []) (n : ℕ) (r C : ℝ)
    (h : ∀ (pre : Schedule) (d : Stage) (rest : Schedule), ds = pre ++ d :: rest →
      truncated P (runs ds n) r (cutoff (pre++[d]) rest n) -
      truncated P (runs ds n) r (cutoff pre (d::rest) n) ≤ C) :
    (𝔼 w : Word (runs ds n), (phi P 1 w + r)⁻¹) ≤ ds.length * C := by
  let T := truncated P (runs ds n) r
  have hs (pre rest : Schedule) (he : ds = pre ++ rest) :
      T ((runs ds n).length+1) ≤ T (cutoff pre rest n) + rest.length * C := by
    induction rest generalizing pre with
    | nil =>
      have he' : pre = ds := by simpa using he.symm
      simp [he',cutoff,endBit]
    | cons d rest ih =>
      have hh := h pre d rest he
      have ht := ih (pre++[d]) (by simpa using he)
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      unfold T at *
      linarith
  have e0 : cutoff [] ds n = 0 := by
    cases ds with
    | nil => contradiction
    | cons d ds => simp [cutoff,endBit]
  have hb := hs [] ds (by simp)
  rw [e0] at hb
  simpa only [T,truncated,closed_all,ite_true,Closed,ite_false,Fintype.expect_const,zero_add] using hb

end Staged

end

end Part

/- Staged.TicketPower -/
section Part

/-!
# Changing one ticket

We measure the change in the suffix density both in mean square and
in chi-squared divergence. For the first few levels the ticket alphabet
and the uniform price bound suffice, regardless of earlier averages.
-/

noncomputable section
namespace Staged.Effect
open Disclosure Finset
open scoped BigOperators Classical

variable {s : Step} {ss : Seq} {t : ℕ} {P : Plan t}

def changeSq (P : Plan t) (θ : F) (E : Finset (Node ss)) (j : Node ss)
    (D : Draw ss t) (w : Word ss) : ℝ :=
  (U P θ E D w - U P θ (insert j E) D w)^2

def changeChi (P : Plan t) (θ : F) (E : Finset (Node ss)) (j : Node ss)
    (D : Draw ss t) (w : Word ss) : ℝ :=
  changeSq P θ E j D w / U P θ (insert j E) D w

def R (P : Plan t) (θ : F) (E : Finset (Node ss)) (j : Node ss) : ℝ :=
  𝔼 D, 𝔼 w, changeSq P θ E j D w

def V (P : Plan t) (θ : F) (E : Finset (Node ss)) (j : Node ss) : ℝ :=
  𝔼 D, 𝔼 w, changeChi P θ E j D w

lemma R_crude (v : Valid ss) (law : Law P ss) (θ : F) (E : Finset (Node ss)) (j : Node ss) :
    R P θ E j ≤ 36 := by
  have he (D : Draw ss t) (w : Word ss) :
      changeSq P θ E j D w ≤ 2*(U P θ E D w)^2 + 2*(U P θ (insert j E) D w)^2 := by
    unfold changeSq
    nlinarith [sq_nonneg (U P θ E D w + U P θ (insert j E) D w)]
  refine le_trans (avg_le fun D => avg_le fun w => he D w) ?_
  simp only [expect_add_distrib, ← mul_expect]
  nlinarith [U_sq v law θ E, U_sq v law θ (insert j E), v.price_max, v.price_min]

private lemma ticket_bound {x y N : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ N*y) : (x-y)^2 / y ≤ (N+1)^2 * y := by
  rcases hy.eq_or_lt with he|he
  · simp [← he]
  rw [div_le_iff₀ he, mul_assoc, ← sq, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) _

lemma V_crude (v : Valid ss) (law : Law P ss) (θ : F) (E : Finset (Node ss)) (j : Node ss) :
    V P θ E j ≤ (2^t + 1)^2 := by
  have he (D : Draw ss t) (w : Word ss) :
      changeChi P θ E j D w ≤ (2^t+1)^2 * U P θ (insert j E) D w := by
    refine ticket_bound (U_nn law _ _ _ _) (U_nn law _ _ _ _) ?_
    have h := Tree.resample_entry E j (fun b => Y_nn law θ b w) D
    rw [card_bits, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  refine le_trans (avg_le fun D => avg_le fun w => he D w) ?_
  simp only [← mul_expect, U_avg v law, mul_one, le_refl]

lemma scale_pos (v : Valid ss) (j : Node ss) : 0 < scale j := by
  induction ss with
  | nil => exact Nat.zero_lt_one
  | cons s ss ih =>
    change Option (Branch s × Node ss) at j
    rcases j with _|⟨b,u⟩
    · exact Nat.zero_lt_one
    · exact Nat.mul_pos (Nat.mul_pos v.head.ar_pos (by positivity)) (ih v.tail u)

lemma scale_bound (v : Valid ss) (j : Node ss) : scale j ≤ (10 * 2^64)^depth j := by
  induction ss with
  | nil => exact le_rfl
  | cons s ss ih =>
    change Option (Branch s × Node ss) at j
    rcases j with _|⟨b,u⟩
    · exact le_rfl
    · change s.ar * 2^s.len * scale u ≤ (10*2^64)^(depth u + 1)
      rw [pow_succ']
      exact Nat.mul_le_mul (Nat.mul_le_mul v.head.ar_le
        (Nat.pow_le_pow_right (by decide) v.head.len_le)) (ih v.tail u)

def K (t : ℕ) : ℝ := (36 + (2^t+1)^2) * (10*2^64)^70

lemma K_ge (t : ℕ) : 1 ≤ K t := by
  unfold K
  exact one_le_mul_of_one_le_of_one_le (by nlinarith [sq_nonneg ((2:ℝ)^t+1)])
    (one_le_pow₀ (by norm_num))

lemma shallow (v : Valid ss) (law : Law P ss) (θ : F) (E : Finset (Node ss)) (j : Node ss)
    (h : depth j ≤ 70) :
    R P θ E j ≤ K t / scale j ∧ V P θ E j ≤ 128 * K t / scale j := by
  have hs : (0:ℝ) < scale j := by exact_mod_cast scale_pos v j
  have hu : (scale j:ℝ) ≤ (10*2^64)^70 := by
    exact_mod_cast (scale_bound v j).trans (Nat.pow_le_pow_right (by positivity) h)
  have he {x : ℝ} (hx : x ≤ 36 + (2^t+1)^2) : x ≤ K t / scale j := by
    rw [le_div_iff₀ hs]
    exact mul_le_mul hx hu hs.le (by positivity)
  have hk : K t ≤ 128 * K t := by linarith [K_ge t]
  exact ⟨he ((R_crude v law θ E j).trans (le_add_of_nonneg_right (by positivity))),
    (he ((V_crude v law θ E j).trans (le_add_of_nonneg_left (by norm_num)))).trans
      (div_le_div_of_nonneg_right hk hs.le)⟩

end Staged.Effect

end

end Part

/- Staged.TicketSplit -/
section Part

/-!
# Factoring the effect of one child

Resampling a single ticket inside a child changes only one factor in
the product of subtree densities. Its siblings multiply both versions
by the same scalar. On a zero segment that scalar also divides out once
from the chi-squared denominator.
-/

noncomputable section
namespace Staged.Effect
open Disclosure Finset
open scoped BigOperators Classical

variable {s : Step} {ss : Seq} {t : ℕ} {P : Plan t}

def joinWord (x : Segment s) (z : Branch s → Word ss) : Word (s :: ss) := (x,z)

lemma split_avg (f : Draw (s :: ss) t → Word (s :: ss) → ℝ) :
    (𝔼 D, 𝔼 w, f D w) =
    𝔼 x : Segment s, 𝔼 a : Bits t, 𝔼 d : Branch s → Draw ss t, 𝔼 z : Branch s → Word ss,
      f ((drawEquiv s ss t).symm (a,d)) (joinWord x z) := by
  rw [expect_comm]
  refine Eq.trans (Tree.avg_prod
    (fun w : Segment s × (Branch s → Word ss) => 𝔼 D, f D w)) ?_
  exact Tree.avg_congr fun x => (expect_comm _ _ _).trans (avg_draw _)

lemma with_siblings {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
    (i : I) (f : I → A → B → ℝ) (g : A → B → ℝ) :
    (𝔼 d : I → A, 𝔼 z : I → B, (∏ j ∈ univ.erase i, f j (d j) (z j)) * g (d i) (z i)) =
    (∏ j ∈ univ.erase i, 𝔼 a, 𝔼 b, f j a b) * 𝔼 a, 𝔼 b, g a b := by
  let h (j : I) (a : A) (b : B) := if j = i then g a b else f j a b
  trans 𝔼 d : I → A, 𝔼 z : I → B, ∏ j, h j (d j) (z j)
  · refine Tree.avg_congr fun d => Tree.avg_congr fun z => ?_
    rw [← prod_erase_mul _ _ (mem_univ i)]
    congr 1
    · exact prod_congr rfl fun j hj => by simp [h,(mem_erase.mp hj).1]
    · simp [h]
  rw [Tree.avg_twist_pi h, ← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  · exact prod_congr rfl fun j hj => by simp [h,(mem_erase.mp hj).1]
  · simp [h]

def siblings (P : Plan t) (θ : F) (E : Finset (Node (s :: ss))) (i : Branch s)
    (d : Branch s → Draw ss t) (z : Branch s → Word ss) : ℝ :=
  ∏ j ∈ univ.erase i, U P θ (part E j) (d j) (z j)

variable (law : Law P (s :: ss)) (θ : F)
  (E : Finset (Node (s :: ss))) (he : root (s :: ss) ∈ E)
  (i : Branch s) (u : Node ss) (x : Segment s) (a : Bits t)
  (d : Branch s → Draw ss t) (z : Branch s → Word ss)

include law he

lemma expansion :
    let b := (1-s.q)*mismatch x
    let c := s.q * siblings P (inherit θ x) E i d z
    let D := (drawEquiv s ss t).symm (a,d)
    U P θ E D (joinWord x z) = b + c * U P (inherit θ x) (part E i) (d i) (z i) ∧
    U P θ (insert (child i u) E) D (joinWord x z) =
      b + c * U P (inherit θ x) (insert u (part E i)) (d i) (z i) := by
  dsimp only
  rw [U_cons law θ E he, U_cons law θ _ (mem_insert_of_mem he)]
  change (1-s.q)*mismatch x +
    s.q * (∏ j, U P (inherit θ x) (part E j) (d j) (z j)) = _ ∧
    (1-s.q)*mismatch x + s.q *
      (∏ j, U P (inherit θ x) (part (insert (child i u) E) j) (d j) (z j)) = _
  constructor
  · rw [← prod_erase_mul _ _ (mem_univ i), siblings, mul_assoc]
  · rw [← prod_erase_mul _ _ (mem_univ i), part_insert_eq, siblings, mul_assoc]
    have h : (∏ j ∈ univ.erase i, U P (inherit θ x)
        (part (insert (child i u) E) j) (d j) (z j)) =
        ∏ j ∈ univ.erase i, U P (inherit θ x) (part E j) (d j) (z j) :=
      prod_congr rfl fun j hj => by rw [part_insert_ne E (mem_erase.mp hj).1]
    rw [h]

lemma square_split :
    changeSq P θ E (child i u) ((drawEquiv s ss t).symm (a,d)) (joinWord x z) =
      s.q^2 * (siblings P (inherit θ x) E i d z ^ 2 *
        changeSq P (inherit θ x) (part E i) u (d i) (z i)) := by
  have h := expansion law θ E he i u x a d z
  rw [changeSq, h.1, h.2, add_sub_add_left_eq_sub, ← mul_sub, mul_pow, mul_pow,
    mul_assoc, changeSq]

omit law he in
private lemma divide_once (c r y : ℝ) : (c*r)^2 / (c*y) = c * (r^2/y) := by
  by_cases hc : c = 0
  · simp [hc]
  rw [mul_pow, pow_two c, mul_div_mul_comm, mul_div_cancel_left₀ _ hc]

lemma chi_split (v : Valid (s :: ss)) :
    changeChi P θ E (child i u) ((drawEquiv s ss t).symm (a,d)) (joinWord x z) ≤
      64 * changeSq P θ E (child i u) ((drawEquiv s ss t).symm (a,d)) (joinWord x z) +
      (if x = 0 then s.q * (siblings P θ E i d z *
        changeChi P θ (part E i) u (d i) (z i)) else 0) := by
  have h := expansion law θ E he i u x a d z
  by_cases hx : x = 0
  · rw [if_pos hx]
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by norm_num)
      (show 0 ≤ changeSq P θ E (child i u) ((drawEquiv s ss t).symm (a,d)) (joinWord x z)
        from sq_nonneg _)))
    rw [changeChi, changeSq, h.1, h.2, add_sub_add_left_eq_sub, ← mul_sub]
    simp only [hx, mismatch_zero, mul_zero, zero_add, inherit, Pi.zero_apply, sum_const_zero,
      sub_zero, divide_once, changeChi, changeSq, mul_assoc, le_refl]
  · rw [if_neg hx, add_zero, changeChi]
    have h0 : 1/64 ≤ U P θ (insert (child i u) E) ((drawEquiv s ss t).symm (a,d)) (joinWord x z) := by
      rw [h.2]
      exact (mismatch_price hx v.head).trans (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg v.head.q_pos.le
          (prod_nonneg fun _ _ => U_nn law.tail _ _ _ _)) (U_nn law.tail _ _ _ _)))
    have hn : 0 ≤ changeSq P θ E (child i u) ((drawEquiv s ss t).symm (a,d)) (joinWord x z) :=
      sq_nonneg _
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) h0)]
    linarith [mul_le_mul_of_nonneg_left h0 hn]

end Staged.Effect

end

end Part

/- Staged.TicketRecursion -/
section Part

/-!
# Averaging over the siblings

In the square estimate each sibling contributes its second moment.
In the divergence estimate the all-zero segment costs only the first
moment of each sibling. On the other segments the mismatch term bounds
the reciprocal of the density.
-/

noncomputable section
namespace Staged.Effect
open Disclosure Finset
open scoped BigOperators Classical

variable {s : Step} {ss : Seq} {t : ℕ} {P : Plan t}

lemma siblings_square (v : Valid ss) (law : Law P ss) (θ : F)
    (E : Finset (Node (s :: ss))) (i : Branch s) (u : Node ss)
    (h : ∀ j, Early 70 (part E j)) :
    (𝔼 d, 𝔼 z, siblings P θ E i d z ^ 2 * changeSq P θ (part E i) u (d i) (z i)) ≤
      moment ss ^ (s.ar - 1) * R P θ (part E i) u := by
  simp only [siblings, ← prod_pow]
  rw [with_siblings i (fun j D w => U P θ (part E j) D w ^ 2)
    (changeSq P θ (part E i) u)]
  apply mul_le_mul_of_nonneg_right _ (Tree.avg_nonneg fun _ => Tree.avg_nonneg fun _ =>
    sq_nonneg _)
  have he : s.ar - 1 = (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  rw [he, ← prod_const]
  exact prod_le_prod (fun _ _ => Tree.avg_nonneg fun _ => Tree.avg_nonneg fun _ =>
    sq_nonneg _) (fun j _ => U_steady v law θ _ (h j))

lemma siblings_chi (v : Valid ss) (law : Law P ss) (θ : F)
    (E : Finset (Node (s :: ss))) (i : Branch s) (u : Node ss) :
    (𝔼 d, 𝔼 z, siblings P θ E i d z * changeChi P θ (part E i) u (d i) (z i)) =
      V P θ (part E i) u := by
  unfold siblings
  rw [with_siblings i (fun j D w => U P θ (part E j) D w) (changeChi P θ (part E i) u)]
  simp only [U_avg v law, prod_const_one, one_mul, V]

lemma R_step (v : Valid (s :: ss)) (law : Law P (s :: ss)) (θ : F)
    (E : Finset (Node (s :: ss))) (i : Branch s) (u : Node ss)
    (he : root (s :: ss) ∈ E) (h : ∀ j, Early 70 (part E j))
    (hr : ∀ δ, R P δ (part E i) u ≤ K t / scale u) :
    R P θ E (child i u) ≤ s.q^2 * (moment ss ^ (s.ar-1) * (K t / scale u)) := by
  rw [R, split_avg]
  refine avg_bound fun x => avg_bound fun a => ?_
  simp_rw [square_split law θ E he i u x a, ← mul_expect]
  have hm : 0 ≤ moment ss := by linarith [v.tail.moment_min]
  exact mul_le_mul_of_nonneg_left ((siblings_square v.tail law.tail _ E i u h).trans
    (mul_le_mul_of_nonneg_left (hr _) (pow_nonneg hm _))) (sq_nonneg _)

lemma V_step (v : Valid (s :: ss)) (law : Law P (s :: ss)) (θ : F)
    (E : Finset (Node (s :: ss))) (i : Branch s) (u : Node ss)
    (he : root (s :: ss) ∈ E) :
    V P θ E (child i u) ≤
      64 * R P θ E (child i u) + s.q * V P θ (part E i) u / 2^s.len := by
  rw [V, R, split_avg, split_avg]
  refine le_trans (avg_le fun x => avg_le fun a => avg_le fun d => avg_le fun z =>
    chi_split law θ E he i u x a d z v) ?_
  simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const]
  apply add_le_add_right
  have hh (x : Segment s) :
      (𝔼 d, 𝔼 z, if x = 0 then s.q *
        (siblings P θ E i d z * changeChi P θ (part E i) u (d i) (z i)) else 0) =
      if x = 0 then s.q * V P θ (part E i) u else 0 := by
    by_cases h : x = 0
    · simp only [h, ↓reduceIte, ← mul_expect, siblings_chi v.tail law.tail]
    · simp [h]
  simp_rw [hh]
  rw [Fintype.expect_eq_sum_div_card, card_bits]
  simp

end Staged.Effect

end

end Part

/- Staged.TicketDepth -/
section Part

/-!
# Decay at the inverse scale of a location

Past the initial seventy levels the second moment pays for the full
increase in scale. For divergence the child term pays only half the
budget, leaving the other half for the square estimate.
-/

noncomputable section
namespace Staged.Effect
open Disclosure Finset
open scoped BigOperators Classical

variable {s : Step} {ss : Seq} {t : ℕ} {P : Plan t}

lemma scale_child (i : Branch s) (u : Node ss) :
    (scale (child i u):ℝ) = s.ar * (2:ℝ)^s.len * scale u := by
  change (↑(s.ar * 2^s.len * scale u):ℝ) = _
  push_cast
  rfl

lemma R_scale (v : Valid (s :: ss)) (law : Law P (s :: ss)) (θ : F)
    (E : Finset (Node (s :: ss))) (i : Branch s) (u : Node ss)
    (he : root (s :: ss) ∈ E) (h : ∀ j, Early 70 (part E j))
    (hr : ∀ δ, R P δ (part E i) u ≤ K t / scale u) :
    R P θ E (child i u) ≤ K t / scale (child i u) := by
  have hs : (0:ℝ) < scale (child i u) := by exact_mod_cast scale_pos v (child i u)
  have hu : (0:ℝ) < scale u := by exact_mod_cast scale_pos v.tail u
  have hk : 0 ≤ K t := by linarith [K_ge t]
  refine (R_step v law θ E i u he h hr).trans ?_
  rw [le_div_iff₀ hs, scale_child]
  calc
    _ = (s.ar * (2:ℝ)^s.len * (s.q^2 * moment ss ^ (s.ar-1))) * K t := by
      field_simp
    _ ≤ _ := mul_le_of_le_one_left hk v.head.decay

lemma V_scale (v : Valid (s :: ss)) (law : Law P (s :: ss)) (θ : F)
    (E : Finset (Node (s :: ss))) (i : Branch s) (u : Node ss)
    (he : root (s :: ss) ∈ E) (hr : R P θ E (child i u) ≤ K t / scale (child i u))
    (hv : V P θ (part E i) u ≤ 128 * K t / scale u) :
    V P θ E (child i u) ≤ 128 * K t / scale (child i u) := by
  have hs : (0:ℝ) < scale (child i u) := by exact_mod_cast scale_pos v (child i u)
  have hu : (0:ℝ) < scale u := by exact_mod_cast scale_pos v.tail u
  have hb : (0:ℝ) < s.ar := by exact_mod_cast v.head.ar_pos
  have hk : 0 ≤ K t := by linarith [K_ge t]
  refine (V_step v law θ E i u he).trans ?_
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hr (by norm_num))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv v.head.q_pos.le)
      (by positivity))) ?_
  rw [le_div_iff₀ hs, scale_child]
  calc
    _ = 64 * K t + (s.ar * s.q) * (128 * K t) := by
      field_simp
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right v.head.flow hk]

lemma decay (v : Valid ss) (law : Law P ss) (θ : F) (E : Finset (Node ss)) (j : Node ss)
    (he : Early (depth j) E) :
    R P θ E j ≤ K t / scale j ∧ V P θ E j ≤ 128 * K t / scale j := by
  induction ss generalizing θ with
  | nil => exact shallow v law θ E j (by change 0 ≤ 70; decide)
  | cons s ss ih =>
    by_cases h : depth j ≤ 70
    · exact shallow v law θ E j h
    change Option (Branch s × Node ss) at j
    rcases j with _|⟨i,u⟩
    · exact (h (by change 0 ≤ 70; decide)).elim
    change Early (depth u + 1) E at he
    change ¬ depth u + 1 ≤ 70 at h
    have hh (j : Branch s) : Early 70 (part E j) := by
      intro a ha
      exact he.part j a (by omega)
    have hr := R_scale v law θ E i u he.root_mem hh
      (fun δ => (ih v.tail law.tail δ (part E i) u (he.part i)).1)
    exact ⟨hr, V_scale v law θ E i u he.root_mem hr
      (ih v.tail law.tail θ (part E i) u (he.part i)).2⟩

end Staged.Effect

end

end Part

/- Staged.TicketPrefix -/
section Part

/-!
# The prefix contribution to a change in density

At a zero prefix only the suffix divergence occurs. At a one prefix
the density is at least one, so only a square difference is needed.
The change in the average weight is bounded by the same square estimate
after averaging the free suffix word.
-/

noncomputable section
namespace Staged.Effect
open Disclosure Finset
open scoped BigOperators Classical

variable {ss : Seq} {t : ℕ} {P : Plan t}

def avgWeight (P : Plan t) (E : Finset (Node ss)) (D : Draw ss t) : ℝ :=
  Tree.resample E (weight P) D

lemma U_mean (P : Plan t) (θ : F) (E : Finset (Node ss)) (D : Draw ss t) :
    (𝔼 w, U P θ E D w) = avgWeight P E D := by
  unfold U avgWeight Tree.resample Y
  rw [expect_comm]
  simp only [← mul_expect, suffix_avg, mul_one]

lemma weight_change (P : Plan t) (θ : F) (E : Finset (Node ss)) (j : Node ss) (D : Draw ss t) :
    (avgWeight P E D - avgWeight P (insert j E) D)^2 ≤ 𝔼 w, changeSq P θ E j D w := by
  rw [← U_mean P θ, ← U_mean P θ, ← expect_sub_distrib]
  exact Tree.avg_sq _

def M (P : Plan t) (E : Finset (Node ss)) (D : Draw ss t) (w : Bridge.Full (Word ss)) :=
  mix ((model P ss).density 1) E D w

lemma M_eq (P : Plan t) (E : Finset (Node ss)) (D : Draw ss t) (b : F) (z : Word ss) :
    M P E D (b,z) = (1-avgWeight P E D / 8) * Tree.stop b + U P (1-b) E D z / 8 := by
  unfold M mix Bridge.Model.density avgWeight U Tree.resample Tree.patch Y
  simp only [model, expect_add_distrib, ← expect_mul, expect_sub_distrib,
    Fintype.expect_const, div_mul_eq_mul_div, ← expect_div]

lemma M_zero (P : Plan t) (E : Finset (Node ss)) (D : Draw ss t) (z : Word ss) :
    M P E D (0,z) = U P 1 E D z / 8 := by
  simp [M_eq]

lemma M_one (P : Plan t) (E : Finset (Node ss)) (D : Draw ss t) (z : Word ss) :
    M P E D (1,z) = (1-avgWeight P E D / 8)*2 + U P 0 E D z / 8 := by
  simp [M_eq]

def delta (P : Plan t) (E : Finset (Node ss)) (j : Node ss) (D : Draw ss t)
    (w : Bridge.Full (Word ss)) : ℝ :=
  (M P E D w - M P (insert j E) D w)^2 / M P (insert j E) D w

lemma delta_zero (P : Plan t) (E : Finset (Node ss)) (j : Node ss) (D : Draw ss t)
    (z : Word ss) : delta P E j D (0,z) = changeChi P 1 E j D z / 8 := by
  rw [delta, M_zero, M_zero, changeChi, changeSq]
  ring

lemma delta_one (v : Valid ss) (law : Law P ss) (E : Finset (Node ss)) (j : Node ss)
    (D : Draw ss t) (z : Word ss) :
    delta P E j D (1,z) ≤ changeSq P 0 E j D z +
      (avgWeight P E D - avgWeight P (insert j E) D)^2 := by
  have hw : avgWeight P (insert j E) D ≤ 3 := avg_bound fun _ => weight_le v law _
  have h : 1 ≤ M P (insert j E) D (1,z) := by
    rw [M_one]
    linarith [U_nn law 0 (insert j E) D z]
  refine le_trans (div_le_self (sq_nonneg _) h) ?_
  rw [M_one, M_one, changeSq]
  let a := U P 0 E D z - U P 0 (insert j E) D z
  let b := avgWeight P E D - avgWeight P (insert j E) D
  have he : (a/8 - b/4)^2 ≤ a^2 + b^2 := by
    nlinarith [sq_nonneg (a+2*b), sq_nonneg a, sq_nonneg b]
  exact le_trans (le_of_eq (by unfold a b; ring)) he

lemma delta_mean (v : Valid ss) (law : Law P ss) (E : Finset (Node ss)) (j : Node ss) :
    (𝔼 D, 𝔼 w, delta P E j D w) ≤ V P 1 E j / 16 + R P 0 E j := by
  have h (D : Draw ss t) :
      (𝔼 w, delta P E j D w) ≤
        (𝔼 z, changeChi P 1 E j D z) / 16 + 𝔼 z, changeSq P 0 E j D z := by
    rw [Tree.avg_prod, Tree.avg_bit]
    have he := Tree.avg_le (delta_one v law E j D)
    rw [expect_add_distrib, Fintype.expect_const] at he
    simp_rw [delta_zero, ← expect_div]
    linarith [weight_change P 0 E j D]
  refine le_trans (Tree.avg_le h) ?_
  rw [expect_add_distrib, ← expect_div]
  exact le_rfl

end Staged.Effect

end

end Part

/- Staged.Influence -/
section Part

/-! # A uniform influence estimate for a single location -/

noncomputable section
namespace Staged
open Disclosure Finset Effect
open scoped BigOperators Classical

/-- All locations at smaller depths have already been averaged.
The estimate is uniform over the remaining order. -/
theorem influence_bound (t : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ss : Seq} {P : Plan t}, Valid ss → Law P ss →
      ∀ E j, j ∉ E → Early (depth j) E →
        Bridge.influence 2 ((model P ss).density 1) E j ≤ C / (scale j : ℝ) := by
  refine ⟨9 * K t, by linarith [K_ge t], ?_⟩
  intro ss P v law E j _ he
  have heq : Bridge.influence 2 ((model P ss).density 1) E j =
      𝔼 D, 𝔼 w, delta P E j D w := by
    simp only [Bridge.influence, Real.rpow_two, sq_abs,
      show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one, delta, M]
  rw [heq]
  refine (delta_mean v law E j).trans ?_
  have h0 := (decay v law 0 E j he).1
  have h1 := (decay v law 1 E j he).2
  exact le_trans (add_le_add (div_le_div_of_nonneg_right h1 (by norm_num : (0:ℝ) ≤ 16))
    h0) (le_of_eq (by ring))

end Staged

end

end Part

/- Statement -/
section Part

/-!
# Classical conditional disclosure of secrets

For the upper bounds Alice holds an input and the secret. Bob holds an n-bit address.
Both see the same uniform random tape. Each sends one message to a referee
who knows both inputs. Neither running time nor public description size
is charged.

The upper bounds quantify over every Alice input type X.
For INDEX take X to be the type of all Boolean functions on n bits.
For a balanced table take X to be the type of n-bit strings.

-/

namespace CDS

/-- Alice uses her input, the secret and the shared tape. Bob uses his own
input and the same tape. The referee sees both inputs and both messages. -/
structure Protocol (X Y R A B : Type) where
  alice : X → ZMod 2 → R → A
  bob : Y → R → B
  decode : X → Y → A → B → ZMod 2

variable {X Y R A B : Type}

/-- The transcript consists of both messages. -/
def Protocol.view (p : Protocol X Y R A B) (x : X) (y : Y) (s : ZMod 2) (r : R) : A × B :=
  (p.alice x s r, p.bob y r)

/-- The probability that `g` takes the value `o` when the tape is uniform. -/
noncomputable def mass {K O : Type} (g : K → O) (o : O) : ℝ :=
  (Nat.card {k : K // g k = o} : ℝ) / Nat.card K

/-- The total variation distance between the laws of `g` and `h` when the
tape is uniform. -/
noncomputable def distance {K O : Type} [Fintype O] (g h : K → O) : ℝ :=
  (∑ o, |mass g o - mass h o|) / 2

/-- Both errors of the protocol for the predicate `f` are at most `ε`. If
`f x y` is true, the referee misses each secret with probability at most `ε`.
If `f x y` is false, the transcripts for the two secrets have total variation
distance at most `ε`. -/
def Protocol.Errors [Fintype A] [Fintype B] (p : Protocol X Y R A B) (f : X → Y → Bool)
    (ε : ℝ) : Prop :=
  (∀ x y, f x y = true → ∀ s, mass (fun r =>
    decide (p.decode x y (p.alice x s r) (p.bob y r) ≠ s)) true ≤ ε) ∧
  ∀ x y, f x y = false → distance (p.view x y 0) (p.view x y 1) ≤ ε

/-- The protocol is perfect for the predicate `f`. If `f x y` is true, the
referee always finds the secret. If `f x y` is false, every transcript occurs
on equally many tapes for the two secrets. -/
def Protocol.Perfect (p : Protocol X Y R A B) (f : X → Y → Bool) : Prop :=
  (∀ x y, f x y = true → ∀ s r, p.decode x y (p.alice x s r) (p.bob y r) = s) ∧
  ∀ x y, f x y = false → ∀ v : A × B,
    Nat.card {r : R // p.view x y 0 r = v} = Nat.card {r : R // p.view x y 1 r = v}

/-- A string of `n` bits. -/
abbrev Input (n : ℕ) := Fin n → Bool

/-- Bob has `n` input bits. The shared tape has `r` independent fair bits.
Alice sends `a` bits and Bob sends `b` bits. -/
abbrev BitProtocol (X : Type) (n r a b : ℕ) :=
  Protocol X (Input n) (Input r) (Input a) (Input b)

/-- Tapes that give Bob's message `b` at address `y`. -/
abbrev Protocol.Fiber (p : Protocol X Y R A B) (y : Y) (b : B) :=
  {r : R // p.bob y r = b}

/-- Error bounds when the tape is uniform on each fiber. A true address
`y'` must decode even after we condition on Bob's message at another address
`y`. At a false address `y` only Alice's message varies on the fiber. -/
def Protocol.ConditionalErrors [Fintype A] (p : Protocol X Y R A B) (f : X → Y → Bool)
    (ε : ℝ) : Prop :=
  (∀ x y b y', f x y' = true → ∀ s, mass (fun r : p.Fiber y b =>
    decide (p.decode x y' (p.alice x s r.val) (p.bob y' r.val) ≠ s)) true ≤ ε) ∧
  ∀ x y b, f x y = false → distance (fun r : p.Fiber y b => p.alice x 0 r.val)
    (fun r : p.Fiber y b => p.alice x 1 r.val) ≤ ε

/-! ## The simultaneous bounds in the paper

The resources are in bits and the constants work uniformly in the
address length, row type and predicate. All powers below are powers of
the positive integer n, with no suppressed factors.
-/

namespace Paper

/-- The order of the four inequalities is Alice, Bob, total, shared tape. -/
def Resources (C e : ℝ) (n r a b : ℕ) : Prop :=
  (a : ℝ) ≤ C * (n : ℝ) ^ (e-1) ∧
  (b : ℝ) ≤ C * (n : ℝ) ^ e ∧
  ((a+b : ℕ) : ℝ) ≤ C * (n : ℝ) ^ e ∧
  (r : ℝ) ≤ C * (n : ℝ) ^ e

/-- Two protocols for the same predicate. Each protocol meets all
four cost bounds and both security requirements simultaneously. -/
def UpperAt (e : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ (X : Type) (f : X → Input n → Bool),
    (∃ (r a b : ℕ) (p : BitProtocol X n r a b),
        p.Errors f (1/100) ∧ Resources C e n r a b) ∧
    (∃ (r a b : ℕ) (p : BitProtocol X n r a b),
        p.Perfect f ∧ Resources C (e+1) n r a b)

end Paper

/-- The total message length and the tape length are each bounded by
a constant times a power of n+1 and a fixed power of the logarithm.
Alice's message has an exponent lower by one. -/
def Costs (C k : ℕ) (e : ℝ) (n r a b : ℕ) : Prop :=
  (a : ℝ) ≤ C * (n + 1 : ℝ) ^ (e - 1) ∧
  ((a + b : ℕ) : ℝ) ≤ C * (n + 1 : ℝ) ^ e * (Nat.log 2 (n+2) : ℝ) ^ k ∧
  (r : ℝ) ≤ C * (n + 1 : ℝ) ^ e * (Nat.log 2 (n+2) : ℝ) ^ k

namespace StageBridge

/-- Both errors and all three cost bounds hold for the same protocol. -/
def Bounded (e : ℝ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (X : Type) (f : X → Input n → Bool),
    ∃ (r a b : ℕ) (p : BitProtocol X n r a b), p.Errors f (1 / 100) ∧ Costs C 0 e n r a b

/-- One perfect protocol satisfying all cost bounds simultaneously for each table. -/
def Perfect (e : ℝ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (X : Type) (f : X → Input n → Bool),
    ∃ (r a b : ℕ) (p : BitProtocol X n r a b), p.Perfect f ∧ Costs C 0 e n r a b

/-- Conditional errors at an explicitly specified branching rate. -/
def AtRate (g : ℝ) : Prop :=
  ∃ C k : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (X : Type) (f : X → Input n → Bool),
    ∃ (r a b : ℕ) (p : BitProtocol X n r a b),
      p.ConditionalErrors f (1 / 100) ∧ Costs C k (3 - 2*g) n r a b

/-- The branching rate for the eighteen-stage schedule. -/
noncomputable def paperRate : ℝ :=
  Real.logb 2 ((2^275 * 3^202 * 5^48 : ℕ) : ℝ) / 2814

/-- Numerical bounds on the concrete rate, together with the corresponding
conditional protocol, before the logarithmic overhead is absorbed. -/
def DetailedRate : Prop :=
  0.25110695582 < paperRate ∧ paperRate < 0.25110695583 ∧ AtRate paperRate

end StageBridge

end CDS

end Part

/- Exact.Counting -/
section Part

/-!
# Counting uniform tapes

A histogram of the right total size has a deterministic sampler. For two laws
on the same tape, total variation is the normalized sum of positive excesses.
We also give the coupling bound and union bound used to repair correctness.
-/

noncomputable section

namespace CDS.Compiler
open scoped BigOperators Classical
open Finset

abbrev Bit := ZMod 2
abbrev Word (a : ℕ) := Fin a → Bit

theorem bit_cases : ∀ s : Bit, s = 0 ∨ s = 1 := by decide

def count {R A : Type} (f : R → A) (v : A) : ℕ := Nat.card {r : R // f r = v}

theorem count_sum {R A : Type} [Fintype R] (f : R → A) (v : A) :
    count f v = ∑ r, if f r = v then 1 else 0 := by
  simp [count, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

theorem total_count {R A : Type} [Fintype R] [Fintype A] (f : R → A) :
    ∑ v, count f v = Nat.card R := by
  simp_rw [count_sum]
  rw [sum_comm]
  simp [Nat.card_eq_fintype_card]

theorem count_reindex {R T A : Type} (e : R ≃ T) (f : T → A) (a : A) :
    count (fun r => f (e r)) a = count f a :=
  Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

theorem sample_counts {R A : Type} [Fintype R] [Fintype A] (w : A → ℕ)
    (hw : ∑ v, w v = Nat.card R) : ∃ f : R → A, ∀ v, count f v = w v := by
  obtain ⟨e⟩ : Nonempty (R ≃ (Σ v, Fin (w v))) := by
    apply Fintype.card_eq.mp
    simpa [Nat.card_eq_fintype_card] using hw.symm
  refine ⟨fun r => (e r).1, fun v => ?_⟩
  rw [count_reindex e Sigma.fst]
  let g : {s : (Σ v, Fin (w v)) // s.1 = v} ≃ Fin (w v) :=
    { toFun := fun ⟨⟨_,i⟩,h⟩ => h ▸ i
      invFun := fun i => ⟨⟨v,i⟩,rfl⟩
      left_inv := by rintro ⟨⟨_,i⟩,rfl⟩; rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr g).trans (Nat.card_fin _)

def excess {R A : Type} [Fintype A] (f g : R → A) : ℕ := ∑ v, (count f v - count g v)

theorem excess_symm {R A : Type} [Fintype R] [Fintype A] (f g : R → A) :
    excess f g = excess g f := by
  have eq : ∑ v, ((count f v - count g v) + count g v) =
      ∑ v, ((count g v - count f v) + count f v) := by
    apply sum_congr rfl
    intro v _
    omega
  simpa only [sum_add_distrib, total_count, Nat.add_right_cancel_iff, excess] using eq

theorem distance_eq_excess {R A : Type} [Fintype R] [Fintype A] (f g : R → A) :
    distance f g = (excess f g : ℝ) / Nat.card R := by
  have atom (v : A) : |mass f v - mass g v| =
      (((count f v - count g v : ℕ) : ℝ) + ((count g v - count f v : ℕ) : ℝ)) / Nat.card R := by
    unfold mass
    change |(count f v : ℝ) / _ - (count g v : ℝ) / _| = _
    rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (Nat.card R) : 0 ≤ (Nat.card R : ℝ))]
    congr 1
    rcases le_total (count f v) (count g v) with h | h
    · have h' : (count f v : ℝ) ≤ count g v := by exact_mod_cast h
      simp [Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr h')]
    · have h' : (count g v : ℝ) ≤ count f v := by exact_mod_cast h
      simp [Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr h')]
  unfold distance
  simp_rw [atom]
  rw [← sum_div, sum_add_distrib]
  simp only [← Nat.cast_sum]
  change ((excess f g : ℝ) + excess g f) / _ / 2 = _
  rw [excess_symm g f]
  ring

theorem mass_sum {R A : Type} [Fintype R] (f : R → A) (v : A) :
    mass f v = (∑ r, if f r = v then (1:ℝ) else 0) / Nat.card R := by
  change (count f v : ℝ) / _ = _
  rw [count_sum]
  push_cast
  rfl

theorem mass_map {R A B : Type} [Fintype R] [Fintype A] (g : A → B) (f : R → A) (b : B) :
    mass (fun r => g (f r)) b = ∑ a, mass f a * (if g a = b then 1 else 0) := by
  simp_rw [mass_sum, div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro r _
  symm
  rw [sum_eq_single (f r)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

theorem distance_map {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
    (g : A → B) (f f' : R → A) :
    distance (fun r => g (f r)) (fun r => g (f' r)) ≤ distance f f' := by
  unfold distance
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp_rw [mass_map, ← sum_sub_distrib, ← sub_mul]
  calc
    _ ≤ ∑ b, ∑ a, |(mass f a - mass f' a) * (if g a = b then 1 else 0)| :=
      sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = _ := by rw [sum_comm]; simp [mul_ite, apply_ite abs]

theorem distance_comm {R A : Type} [Fintype A] (f g : R → A) :
    distance f g = distance g f := by simp [distance, abs_sub_comm]

theorem distance_triangle {R A : Type} [Fintype A] (f g h : R → A) :
    distance f h ≤ distance f g + distance g h := by
  unfold distance
  rw [← add_div, ← sum_add_distrib]
  gcongr with a
  exact abs_sub_le _ _ _

theorem distance_couple {R A : Type} [Fintype R] [Fintype A] (f g : R → A) :
    distance f g ≤ mass (fun r => decide (f r ≠ g r)) true := by
  rw [distance_eq_excess]
  change (excess f g : ℝ) / _ ≤ (count _ _ : ℝ) / _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  rw [count_sum]
  unfold excess
  calc
    _ ≤ ∑ a, ∑ r, if f r = a ∧ f r ≠ g r then 1 else 0 := by
      apply sum_le_sum
      intro a _
      rw [count_sum, count_sum, Nat.sub_le_iff_le_add, ← sum_add_distrib]
      apply sum_le_sum
      intro r _
      split_ifs <;> grind
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      by_cases h : f r = g r <;> simp [h]

theorem avg_prod {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    𝔼 t, f t = 𝔼 a, 𝔼 b, f (a,b) := by
  simpa only [univ_product_univ] using expect_product (univ : Finset A) (univ : Finset B) f

theorem mass_nonneg {R X : Type} (f : R → X) (x : X) : 0 ≤ mass f x := by
  unfold mass
  positivity

theorem sum_mass {R X : Type} [Fintype R] [Nonempty R] [Fintype X] (f : R → X) :
    ∑ x, mass f x = 1 := by
  change (∑ x, (count f x : ℝ) / Nat.card R) = 1
  rw [← sum_div, ← Nat.cast_sum, total_count, div_self (by exact_mod_cast Nat.card_pos.ne')]

theorem mass_eq_avg {R X : Type} [Fintype R] (f : R → X) (x : X) :
    mass f x = 𝔼 r, if f r = x then (1:ℝ) else 0 := by
  rw [mass_sum, Fintype.expect_eq_sum_div_card, Nat.card_eq_fintype_card]

/-- An event contained in another has no greater probability. -/
theorem mass_mono {R : Type} [Fintype R] {E F : R → Prop} {hE : DecidablePred E}
    {hF : DecidablePred F} (h : ∀ r, E r → F r) :
    mass (fun r => decide (E r)) true ≤ mass (fun r => decide (F r)) true := by
  simp_rw [mass_eq_avg]
  apply Finset.expect_le_expect
  intro r _
  by_cases hE : E r
  · simp [hE, h r hE]
  · by_cases hF : F r <;> simp [hE, hF]

/-- The union bound. -/
theorem mass_exists_le {R I : Type} [Fintype R] [Fintype I] (E : I → R → Prop)
    {hE : ∀ i, DecidablePred (E i)} {hex : DecidablePred fun r => ∃ i, E i r} :
    mass (fun r => decide (∃ i, E i r)) true ≤ ∑ i, mass (fun r => decide (E i r)) true := by
  simp_rw [mass_eq_avg]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro r _
  split_ifs with h
  · have h' : ∃ i, E i r := by simpa using h
    obtain ⟨i, hi⟩ := h'
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ i))
    · simp [hi]
    · split_ifs <;> norm_num
  · exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num

/-- Two functions of the tape that agree outside an event are at most the
probability of the event apart. -/
theorem distance_le_mass {R O : Type} [Fintype R] [Fintype O] (g h : R → O) (F : R → Prop)
    {hF : DecidablePred F} (himp : ∀ r, g r ≠ h r → F r) :
    distance g h ≤ mass (fun r => decide (F r)) true :=
  (distance_couple g h).trans (mass_mono himp)

theorem mass_reindex {R T O : Type} (e : R ≃ T) (f : T → O) (o : O) :
    mass (fun r => f (e r)) o = mass f o := by
  change (count _ _ : ℝ) / Nat.card R = (count f o : ℝ) / Nat.card T
  rw [count_reindex e f, Nat.card_congr e]

theorem distance_reindex {R T O : Type} [Fintype O] (e : R ≃ T) (f g : T → O) :
    distance (fun r => f (e r)) (fun r => g (e r)) = distance f g := by
  simp only [distance, mass_reindex e]

end CDS.Compiler

end

end Part

/- Staged.Pricing -/
section Part

/-!
# Realizing the split law with fair bits

Give every possible outcome enough tickets to pay for its target mass
times its cost. The strict price inequality pays for one extra ticket
at each outcome, so a common finite ticket length suffices. The exact
likelihood ratio restores the target mass at every outcome.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

open Filter

private lemma sample_dominating {A : Type} [Fintype A] [Nonempty A] (p : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a < 1) :
    ∀ᶠ t : ℕ in atTop, ∃ f : Bits t → A, ∀ a, p a < CDS.mass f a := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually
    (eventually_ge_atTop ((Fintype.card A : ℝ) / (1 - ∑ a, p a)))
  filter_upwards [ht] with t h
  let N := Nat.card (Bits t)
  have he : (N : ℝ) = 2^t := by simp [N, Nat.card_eq_fintype_card]
  have hN : (0:ℝ) < N := by rw [he]; positivity
  change _ ≤ (2:ℝ)^t at h
  rw [← he, div_le_iff₀ (by linarith : 0 < 1 - ∑ a, p a)] at h
  let n (a : A) := ⌊p a * N⌋₊ + 1
  have hc : ∑ a, n a ≤ N := by
    have hc' : (∑ a, (n a : ℝ)) ≤ N := by
      calc
        _ ≤ ∑ a, (p a * N + 1) := by
          refine sum_le_sum fun a _ => ?_
          simpa only [n, Nat.cast_add, Nat.cast_one, add_le_add_iff_right] using
            Nat.floor_le (mul_nonneg (hp a) hN.le)
        _ ≤ _ := by
          rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
          linarith
    exact_mod_cast hc'
  let a₀ := Classical.arbitrary A
  let w (a : A) := n a + if a = a₀ then N - ∑ b, n b else 0
  have hw : ∑ a, w a = N := by
    simpa [w, sum_add_distrib] using Nat.add_sub_of_le hc
  obtain ⟨f,hf⟩ := CDS.Compiler.sample_counts (R:=Bits t) w hw
  refine ⟨f, fun a => ?_⟩
  change p a < (CDS.Compiler.count f a : ℝ) / N
  rw [hf, lt_div_iff₀ hN]
  have hlt : p a * N < (n a : ℝ) := by
    simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (p a * N)
  exact lt_of_lt_of_le hlt (by exact_mod_cast (Nat.le_add_right (n a) _))

private lemma avg_histogram {A : Type} [Fintype A] {t : ℕ} (f : Bits t → A) (g : A → ℝ) :
    (𝔼 b, g (f b)) = ∑ a, CDS.mass f a * g a := by
  simp_rw [CDS.Compiler.mass_eq_avg, expect_mul]
  rw [← expect_sum_comm]
  exact Tree.avg_congr fun b => by simp

variable {s : Step} {ss : Seq} {ds : Schedule} {t : ℕ} {P : Plan t}

def cap (s : Step) : ℝ := if s = reset then 3 else s.price

def toll (s : Step) : Option (Fin s.len) → ℝ
  | none => cap s ^ s.ar
  | some _ => theta

def target (s : Step) : Option (Fin s.len) → ℝ
  | none => s.q
  | some _ => (1 - s.q) / s.len

lemma budget_cap (o : Ordinary s) : (1-s.q)*theta + s.q * cap s ^ s.ar < s.price := by
  by_cases he : s = reset
  · subst s
    rw [cap, if_pos rfl]
    exact (reset_regular (le_refl 3) (le_refl 2)).budget
  · rw [cap, if_neg he]
    exact o.budget

lemma target_nn (o : Ordinary s) (a : Option (Fin s.len)) : 0 ≤ target s a := by
  cases a
  · exact o.q_pos.le
  · exact div_nonneg (by linarith [o.q_le]) (by positivity)

lemma toll_nn (o : Ordinary s) (a : Option (Fin s.len)) : 0 ≤ toll s a := by
  cases a
  · have hc : 0 ≤ cap s := by unfold cap; split <;> linarith [o.price_min]
    exact pow_nonneg hc _
  · norm_num [toll,theta]

lemma funded (o : Ordinary s) :
    ∀ᶠ t : ℕ in atTop, ∃ f : Bits t → Option (Fin s.len),
    ∀ a, target s a * toll s a / s.price < CDS.mass f a := by
  have hp : 0 < s.price := by linarith [o.price_min]
  have hl : (0:ℝ) < s.len := by exact_mod_cast o.len_pos
  refine sample_dominating _ (fun a =>
    div_nonneg (mul_nonneg (target_nn o a) (toll_nn o a)) hp.le) ?_
  rw [← sum_div, div_lt_iff₀ hp, Fintype.sum_option]
  simp only [target,toll,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one_mul]
  convert budget_cap o using 1 <;> first | rfl | field_simp
  ring

def fundedSteps (ds : Schedule) : Finset Step := insert reset (ds.map Stage.step).toFinset

lemma legal_funded (hl : Legal ds) :
    ∀ᶠ t : ℕ in atTop, ∀ s ∈ fundedSteps ds, ∃ f : Bits t → Option (Fin s.len),
    ∀ a, target s a * toll s a / s.price < CDS.mass f a := by
  refine (Finset.eventually_all _).mpr ?_
  intro s hs
  apply funded
  rcases mem_insert.mp hs with he | h
  · subst s
    exact reset_regular (by norm_num [reset]) (by norm_num [reset])
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact hl d hd

lemma uniform_leaf (t : ℕ) (ht : 5 ≤ t) :
    ∃ f : Bits t → Fin 32, ∀ g : Fin 32 → ℝ, (𝔼 b, g (f b)) = 𝔼 i, g i := by
  have hc : Fintype.card (Bits t) = Fintype.card (Fin 32 × Bits (t-5)) := by
    rw [Fintype.card_prod, Fintype.card_fin, card_bits, card_bits]
    change 2 ^ t = 2 ^ 5 * 2 ^ (t - 5)
    rw [← pow_add, Nat.add_sub_of_le ht]
  let e := Fintype.equivOfCardEq hc
  refine ⟨fun b => (e b).1, fun g => ?_⟩
  rw [Fintype.expect_equiv e _ (fun p => g p.1) (fun b => rfl), Tree.avg_prod]
  simp

lemma local_plan (hl : Legal ds) :
    ∃ t : ℕ, ∃ P : Plan t, Law P [] ∧ ∀ s ∈ fundedSteps ds, LawAt P s (cap s) := by
  obtain ⟨t,ht,hs⟩ := ((eventually_ge_atTop 5).and (legal_funded hl)).exists
  obtain ⟨l,hl'⟩ := uniform_leaf t ht
  have hex (s : Step) : ∃ f : Bits t → Option (Fin s.len),
      s ∈ fundedSteps ds → ∀ a, target s a * toll s a / s.price < CDS.mass f a := by
    by_cases h : s ∈ fundedSteps ds
    · obtain ⟨f,hf⟩ := hs s h
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ => none, fun he => (h he).elim⟩
  choose f hf using hex
  let ratio (s : Step) (a : Option (Fin s.len)) := target s a / CDS.mass (f s) a
  let P : Plan t := ⟨f,fun s b => ratio s (f s b),l⟩
  refine ⟨t, P, hl', fun s hs' => ?_⟩
  have o : Ordinary s := by
    rcases mem_insert.mp hs' with he | h
    · subst s
      exact reset_regular (by norm_num [reset]) (by norm_num [reset])
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact hl d hd
  have hp : 0 < s.price := by linarith [o.price_min]
  have hm (a) : 0 < CDS.mass (f s) a := lt_of_le_of_lt
    (div_nonneg (mul_nonneg (target_nn o a) (toll_nn o a)) hp.le) (hf s hs' a)
  have hbound (a) : ratio s a * toll s a ≤ s.price := by
    dsimp [ratio]
    rw [div_mul_eq_mul_div, div_le_iff₀ (hm a), mul_comm s.price]
    exact ((div_lt_iff₀ hp).mp (hf s hs' a)).le
  constructor
  · exact fun b => div_nonneg (target_nn o _) (hm _).le
  · intro b k he
    have ha := hbound (P.choose s b)
    rw [show toll s (P.choose s b) = theta by rw [he]; rfl] at ha
    exact ha
  · intro b he
    have ha := hbound (P.choose s b)
    rw [show toll s (P.choose s b) = cap s ^ s.ar by rw [he]; rfl] at ha
    exact ha
  · intro g
    rw [avg_histogram (f s) (fun a => ratio s a * g a)]
    have he (a) : CDS.mass (f s) a * (ratio s a * g a) = target s a * g a := by
      dsimp [ratio]
      rw [← mul_assoc, mul_div_cancel₀ _ (hm a).ne']
    simp_rw [he]
    rw [Fintype.sum_option, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    simp only [target, ← mul_sum]
    ring

lemma LawAt.weaken {c c' : ℝ} (hc : LawAt P s c) (h0 : 0 ≤ c') (hle : c' ≤ c) :
    LawAt P s c' := by
  refine { hc with go := ?_ }
  intro a ha
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle _) (hc.nn _)).trans (hc.go a ha)

lemma law_repeat (v : Valid ss) (h : Law P ss) (o : Ordinary s) (n : ℕ)
    (hs : LawAt P s (cap s)) (hr : LawAt P reset (cap reset)) :
    Law P (List.replicate n s ++ reset :: ss) := by
  induction n with
  | zero =>
    rw [cap, if_pos rfl] at hr
    exact ⟨hr.weaken (by linarith [v.price_min]) v.price_max, h⟩
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    have hv := valid_repeat o n v
    refine ⟨hs.weaken (by linarith [hv.price_min]) ?_, ih⟩
    rw [cap]; split
    · exact hv.price_max
    · cases n with
      | zero => exact o.price_min
      | succ _ => simp [List.replicate_succ,price]

lemma runs_law (hl : Legal ds) (n : ℕ) (h₀ : Law P [])
    (h : ∀ s ∈ fundedSteps ds, LawAt P s (cap s)) : Law P (runs ds n) := by
  induction ds with
  | nil => exact h₀
  | cons d ds ih =>
    have hv : Legal ds := fun d hd => hl d (by simp [hd])
    rw [runs_cons, Stage.run, List.append_assoc, List.singleton_append]
    refine law_repeat (hv.valid n) (ih hv ?_) (hl d (by simp)) _ (h _ ?_) (h _ ?_)
    · intro s hs
      apply h
      simp only [fundedSteps,List.map_cons,List.toFinset_cons,mem_insert] at *
      tauto
    · simp [fundedSteps]
    · simp [fundedSteps]

theorem plan_exists (hl : Legal ds) : ∃ t : ℕ, ∃ P : Plan t, ∀ n : ℕ, Law P (runs ds n) := by
  obtain ⟨t,P,h₀,h⟩ := local_plan hl
  exact ⟨t,P,fun n => runs_law hl n h₀ h⟩

end Staged

end

end Part

/- Bridge.Detector -/
section Part

/-!
# Detecting true inputs

Conditionally on the complete ticket array, the prefix choice is still
random. On a true input a background word cannot be a hit. Each pulse
produces a hit with probability at least η, for every ticket array.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

variable {J W I : Type} {t : ℕ} {P : Model J W t} {C η r : ℝ}

def Model.signal (P : Model J W t) (r : ℝ) (θ : F) (z : Draw J t) (w : Full W) : ℝ :=
  blend r (P.density θ z w)

def Model.alarm (P : Model J W t) (w : I → Full W) : F :=
  if ∃ i, P.hit (w i) then 1 else 0

variable [Fintype W]

theorem Bounds.nonneg (hp : Bounds P C η) (θ : F) (D : Draw J t) (w : Full W) :
    0 ≤ P.density θ D w := by
  have hn : 0 ≤ Tree.stop w.1 := by unfold Tree.stop; split <;> norm_num
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hp.skip_range D).2) hn)
    (mul_nonneg (hp.skip_range D).1 (hp.suffix_nonneg _ _ _))

variable [Nonempty W]

theorem stop_avg : (𝔼 b, Tree.stop b) = 1 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [Tree.stop, Tree.Bit, ZMod.card]

theorem Bounds.avg (hp : Bounds P C η) (θ : F) (D : Draw J t) :
    (𝔼 w, P.density θ D w) = 1 := by
  rw [avg_product]
  simp only [Model.density, expect_add_distrib, ← mul_expect, Fintype.expect_const,
    hp.suffix_avg, stop_avg]
  ring

theorem signal_mean (hp : Bounds P C η) (r : ℝ) (θ : F) (D : Draw J t) :
    (𝔼 w, P.signal r θ D w) = 1 := by
  unfold Model.signal
  rw [blend_avg, hp.avg, blend_one]

variable [Fintype I]

omit [Fintype W] [Nonempty W] in
theorem error_product (P : Model J W t) (w : I → Full W) (p : I → ℝ) :
    (∏ i, p i) * (if P.alarm w = 1 then 0 else 1) =
      ∏ i, (p i * if P.hit (w i) then 0 else 1) := by
  by_cases hh : ∃ i, P.hit (w i)
  · rw [show P.alarm w = 1 from if_pos hh, if_pos rfl, mul_zero]
    obtain ⟨i,hi⟩ := hh
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm
  · simp [Model.alarm, show ∀ i, ¬ P.hit (w i) by simpa using hh]

theorem correct [DecidableEq I] (hp : Bounds P C η) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hs : 1000 ≤ (Fintype.card I : ℝ) * r * η)
    (z : I → Draw J t) (s : F) :
    (𝔼 w : I → Full W, (∏ i, P.signal (pulseRate r s) 0 (z i) (w i)) *
      (if P.alarm w = s then 0 else 1)) ≤ 1/1000 := by
  rcases zcases s with rfl|rfl
  · have zero (w : I → Full W) :
        (∏ i, P.signal (pulseRate r 0) 0 (z i) (w i)) *
          (if P.alarm w = 0 then 0 else 1) = 0 := by
      by_cases hh : ∃ i, P.hit (w i)
      · obtain ⟨i,hi⟩ := hh
        rw [prod_eq_zero (mem_univ i) (by simp [Model.signal,pulseRate,hp.no_hit (z i) _ hi]),
          zero_mul]
      · simp [Model.alarm,hh]
    simp only [zero, Fintype.expect_const]; norm_num
  let a := 𝔼 w : Full W, if P.hit w then (1:ℝ) else 0
  have h0 : 0 ≤ a := expect_nonneg fun _ _ => by split <;> norm_num
  have h1 : a ≤ 1 := avg_bound fun _ => by split <;> norm_num
  have miss (i : I) :
      (𝔼 w, P.signal r 0 (z i) w * (if P.hit w then 0 else 1)) = 1 - r*a := by
    have eq (w : Full W) :
        P.signal r 0 (z i) w * (if P.hit w then 0 else 1) =
          P.signal r 0 (z i) w - r * (if P.hit w then 1 else 0) := by
      split
      · next h => simp [Model.signal,blend,hp.no_hit (z i) w h]
      · simp
    simp_rw [eq]
    rw [expect_sub_distrib, ← mul_expect, signal_mean hp]
  simp only [pulseRate, one_ne_zero, ↓reduceIte]
  simp_rw [error_product]
  rw [avg_coords (fun i w => P.signal r 0 (z i) w * (if P.hit w then 0 else 1))]
  simp only [miss, prod_const, card_univ]
  apply miss_bound (mul_nonneg hr.1 h0) (by nlinarith [mul_le_mul_of_nonneg_right hr.2 h0]) _
  rw [← mul_assoc]
  exact hs.trans (mul_le_mul_of_nonneg_left hp.hit_prob
    (mul_nonneg (by positivity) hr.1))

end Bridge

end

end Part

/- Bridge.Moment -/
section Part

/-!
# Power moments of a local change of density

The centered power controls the likelihood moment with linear term
integrating to zero. Mixing with a constant density cannot increase the
centered power. We allow zero densities and any power in (1, 2].
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

variable {p r x y : ℝ}

theorem rpow_succ (hx : 0 ≤ x) (hp : 1 < p) :
    x ^ p = x ^ (p - 1) * x := by
  rw [← Real.rpow_add_one' hx (by linarith : p - 1 + 1 ≠ 0), sub_add_cancel]

theorem rpow_center (hp : p ∈ Set.Ioc (1:ℝ) 2) (hx : 0 ≤ x) :
    x ^ p ≤ 1 + p * (x - 1) + |x - 1| ^ p := by
  have hp0 : 0 ≤ p - 1 := sub_nonneg.mpr hp.1.le
  have hp1 : p - 1 ≤ 1 := by linarith [hp.2]
  have h := rpow_one_add_le_one_add_mul_self (show -1 ≤ x - 1 by linarith) hp0 hp1
  rw [show 1 + (x-1) = x by ring] at h
  rw [rpow_succ hx hp.1, rpow_succ (abs_nonneg _) hp.1]
  rcases le_total 1 x with hl|hl
  · have h' := Real.rpow_add_le_add_rpow (by norm_num : (0:ℝ) ≤ 1)
      (sub_nonneg.mpr hl) hp0 hp1
    rw [show 1 + (x-1) = x by ring, Real.one_rpow] at h'
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    nlinarith [mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr hl)]
  · have h' := Real.rpow_add_le_add_rpow hx (sub_nonneg.mpr hl) hp0 hp1
    rw [show x + (1-x) = 1 by ring, Real.one_rpow] at h'
    rw [abs_of_nonpos (sub_nonpos.mpr hl), neg_sub]
    nlinarith [mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr hl)]

theorem rpow_density (hp : p ∈ Set.Ioc (1:ℝ) 2) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ p / y ^ (p - 1) ≤ y + p * (x - y) + |x - y| ^ p / y ^ (p - 1) := by
  rcases hy.eq_or_lt with h|h
  · subst y
    simp only [Real.zero_rpow (by linarith [hp.1] : p - 1 ≠ 0), div_zero, sub_zero, zero_add,
      add_zero]
    exact mul_nonneg (by linarith [hp.1]) hx
  have H := mul_le_mul_of_nonneg_right (rpow_center hp (div_nonneg hx h.le)) h.le
  rw [Real.div_rpow hx h.le, div_sub_one h.ne', abs_div, abs_of_pos h,
    Real.div_rpow (abs_nonneg _) h.le] at H
  rw [Real.rpow_sub_one h.ne']
  have hp' := Real.rpow_pos_of_pos h p
  field_simp at H ⊢
  linarith

theorem blend_divergence (hp : 1 < p) (hr : r ∈ Set.Ico (0:ℝ) 1)
    (hy : 0 ≤ y) (hz : y = 0 → x = 0) :
    |blend r x - blend r y| ^ p / (blend r y) ^ (p - 1) ≤ |x - y| ^ p / y ^ (p - 1) := by
  have h0 : 0 < 1 - r := sub_pos.mpr hr.2
  rcases hy.eq_or_lt with h|h
  · simp [← h, hz h.symm, Real.zero_rpow (by linarith : p ≠ 0)]
  have h1 : 0 < blend r y := add_pos_of_nonneg_of_pos hr.1 (mul_pos h0 h)
  have he : |blend r x - blend r y| = (1-r) * |x-y| := by
    rw [show blend r x - blend r y = (1-r)*(x-y) by unfold blend; ring, abs_mul,
      abs_of_pos h0]
  have h2 : (1-r)^p * y^(p-1) ≤ (blend r y)^(p-1) := by
    calc
      _ ≤ (1-r)^(p-1) * y^(p-1) := mul_le_mul_of_nonneg_right (by
        rw [rpow_succ h0.le hp]
        exact mul_le_of_le_one_right (by positivity) (by linarith [hr.1])) (by positivity)
      _ = ((1-r)*y)^(p-1) := (Real.mul_rpow h0.le h.le).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left hr.1)
        (sub_nonneg.mpr hp.le)
  rw [he, Real.mul_rpow h0.le (abs_nonneg _), div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [mul_left_comm, mul_assoc, mul_comm] using
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ |x-y|^p)

theorem influence_blend {J W : Type} [Fintype W] [Fintype J] [DecidableEq J] {t : ℕ}
    (hp : 1 < p) (hr : r ∈ Set.Ico (0:ℝ) 1)
    (f : Draw J t → W → ℝ) (hn : ∀ z w, 0 ≤ f z w)
    (E : Finset J) (j : J) (hj : j ∉ E) :
    influence p (fun z w => blend r (f z w)) E j ≤ influence p f E j := by
  have h (S : Finset J) (z : J → Bits t) (w : W) :
      mix (fun z w => blend r (f z w)) S z w = blend r (mix f S z w) :=
    blend_avg r _
  unfold influence
  simp_rw [h]
  refine avg_le fun z => avg_le fun w => blend_divergence hp hr
    (expect_nonneg fun _ _ => hn _ _) ?_
  intro hc
  rw [← mix_insert f E j hj] at hc
  have ha (l : Bits t) (_ : l ∈ univ) : 0 ≤ mix f E (Function.update z j l) w :=
    expect_nonneg fun _ _ => hn _ _
  simpa only [Function.update_eq_self] using
    (expect_eq_zero_iff_of_nonneg ha).mp hc (z j) (mem_univ _)

end Bridge

end

end Part

/- Bridge.Clip -/
section Part

/-!
# Discarding batches with large likelihood

We work with an arbitrary single-slot distribution. For each fixed seed
the power moment over a batch is at most the exponential of its total
influence. This bounds the mass lost by discarding a whole sample if
one of its batches has likelihood above the threshold.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

/-- All the public randomness and the output of one slot are grouped
into R. Only distinct seeds require a mixed second moment. -/
structure Law (R U : Type) [Fintype R] (p l : ℝ) where
  f : R → U → ℝ
  b : R → ℝ
  f_nn : ∀ x u, 0 ≤ f x u
  b_nn : ∀ x, 0 ≤ b x
  support : ∀ x, b x = 0 → ∀ u, f x u = 0
  f_mean : ∀ u, (𝔼 x, f x u) = 1
  b_mean : (𝔼 x, b x) = 1
  cross : ∀ u v, u ≠ v → (𝔼 x, f x u * f x v / b x) ≤ 1
  moment : ∀ u, (𝔼 x, (f x u)^p / (b x)^(p-1)) ≤ 1 + l

namespace Law

variable {I G R U : Type} [Fintype I] [Fintype R] {p l C H : ℝ}
  (P : Law R U p l) (d : I → G)

def base (x : I → R) : ℝ := ∏ i, P.b (x i)
def raw (x : I → R) (u : G → U) : ℝ := ∏ i, P.f (x i) (u (d i))

variable [DecidableEq G]

def keep (H : ℝ) (x : I → R) (u : G → U) : Prop :=
  ∀ g, (∏ i ∈ univ.filter (fun i => d i = g), P.f (x i) (u (d i))) ≤
    H * ∏ i ∈ univ.filter (fun i => d i = g), P.b (x i)

def cut (H : ℝ) (x : I → R) (u : G → U) : ℝ :=
  if P.keep d H x u then P.raw d x u else 0

def penalty (g : G) (x : I → R) (u : G → U) : ℝ :=
  ∏ i, if d i = g then (P.f (x i) (u (d i)))^p / (P.b (x i))^(p-1)
    else P.f (x i) (u (d i))

omit [DecidableEq G] in
theorem raw_nn (x : I → R) (u : G → U) : 0 ≤ P.raw d x u :=
  prod_nonneg fun _ _ => P.f_nn _ _

theorem cut_nn (H : ℝ) (x : I → R) (u : G → U) : 0 ≤ P.cut d H x u := by
  unfold cut
  split
  · exact P.raw_nn _ _ _
  · exact le_rfl

theorem cut_le (H : ℝ) (x : I → R) (u : G → U) : P.cut d H x u ≤ P.raw d x u := by
  unfold cut
  split
  · exact le_rfl
  · exact P.raw_nn _ _ _

theorem penalty_nn (g : G) (x : I → R) (u : G → U) : 0 ≤ P.penalty d g x u := by
  apply prod_nonneg
  intro i _
  split
  · exact div_nonneg (Real.rpow_nonneg (P.f_nn _ _) _) (Real.rpow_nonneg (P.b_nn _) _)
  · exact P.f_nn _ _

private theorem product_rpow {A : Type} (s : Finset A) (f : A → ℝ) (hf : ∀ i, 0 ≤ f i)
    (p : ℝ) : ∏ i ∈ s, (f i)^p = (∏ i ∈ s, f i)^p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, ih, Real.mul_rpow (hf a) (prod_nonneg fun i _ => hf i)]

private theorem heavy {x y : ℝ} (hp : 1 < p) (hH : 0 < H) (hy : 0 ≤ y)
    (hz : y = 0 → x = 0) (h : H*y < x) :
    x * H^(p-1) ≤ x^p / y^(p-1) := by
  rcases hy.eq_or_lt with he|he
  · rw [← he, hz he.symm, mul_zero] at h
    exact (lt_irrefl _ h).elim
  have hx := (mul_pos hH he).trans h
  have h' := Real.rpow_le_rpow (mul_nonneg hH.le he.le) h.le (sub_nonneg.mpr hp.le)
  rw [Real.mul_rpow hH.le he.le] at h'
  rw [le_div_iff₀ (by positivity), rpow_succ hx.le hp, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h' hx.le).trans_eq (mul_comm _ _)

theorem loss [Fintype G] (hp : 1 < p) (hH : 0 < H) (x : I → R) (u : G → U) :
    P.raw d x u - P.cut d H x u ≤ ∑ g, P.penalty d g x u / H^(p-1) := by
  have hn (g : G) (_ : g ∈ univ) : 0 ≤ P.penalty d g x u / H^(p-1) :=
    div_nonneg (P.penalty_nn _ _ _ _) (by positivity)
  by_cases hk : P.keep d H x u
  · rw [cut, if_pos hk, sub_self]
    exact sum_nonneg hn
  rw [cut, if_neg hk, sub_zero]
  unfold keep at hk
  push Not at hk
  obtain ⟨g,hg⟩ := hk
  refine le_trans ?_ (single_le_sum hn (mem_univ g))
  have hz : (∏ i ∈ univ.filter (fun i => d i = g), P.b (x i)) = 0 →
      (∏ i ∈ univ.filter (fun i => d i = g), P.f (x i) (u (d i))) = 0 := by
    intro he
    obtain ⟨i,hi,hb⟩ := prod_eq_zero_iff.mp he
    exact prod_eq_zero hi (P.support _ hb _)
  have he := heavy hp hH (prod_nonneg fun _ _ => P.b_nn _) hz hg
  rw [le_div_iff₀ (by positivity), raw, penalty, prod_ite, prod_div_distrib,
    product_rpow _ _ (fun i => P.f_nn _ _), product_rpow _ _ (fun i => P.b_nn _),
    ← prod_filter_mul_prod_filter_not univ (fun i => d i = g), mul_right_comm]
  exact mul_le_mul_of_nonneg_right he (prod_nonneg fun _ _ => P.f_nn _ _)

variable [DecidableEq I]

theorem penalty_mean (hl : 0 ≤ l) (g : G)
    (hc : ((univ.filter fun i => d i = g).card : ℝ) * l ≤ C) (u : G → U) :
    (𝔼 x, P.penalty d g x u) ≤ Real.exp C := by
  unfold penalty
  rw [avg_coords (fun i x => if d i = g then (P.f x (u (d i)))^p / (P.b x)^(p-1)
    else P.f x (u (d i)))]
  refine le_trans (b := ∏ i, if d i = g then (1 + l) else 1) ?_ ?_
  · apply prod_le_prod
    · intro i _
      apply expect_nonneg
      intro x _
      split
      · exact div_nonneg (Real.rpow_nonneg (P.f_nn _ _) _) (Real.rpow_nonneg (P.b_nn _) _)
      · exact P.f_nn _ _
    intro i _
    by_cases h : d i = g
    · simpa only [if_pos h] using P.moment (u (d i))
    · simp [h, P.f_mean]
  rw [← prod_filter, prod_const]
  refine le_trans ?_ (Real.exp_le_exp.mpr hc)
  rw [Real.exp_nat_mul, add_comm]
  exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp _) _

theorem loss_mean [Fintype G] (hp : 1 < p) (hH : 0 < H) (hl : 0 ≤ l)
    (hc : ∀ g, ((univ.filter fun i => d i = g).card : ℝ) * l ≤ C) (u : G → U) :
    (𝔼 x, (P.raw d x u - P.cut d H x u)) ≤ Fintype.card G * (Real.exp C / H^(p-1)) := by
  refine le_trans (avg_le fun x => P.loss d hp hH x u) ?_
  rw [expect_sum_comm]
  have h (g : G) (_ : g ∈ univ) :
      (𝔼 x, P.penalty d g x u / H^(p-1)) ≤ Real.exp C / H^(p-1) := by
    rw [← expect_div]
    exact div_le_div_of_nonneg_right (P.penalty_mean d hl g (hc g) u) (by positivity)
  simpa only [card_univ, nsmul_eq_mul] using sum_le_card_nsmul univ _ _ h

end Law
end Bridge

end

end Part

/- Bridge.Collision -/
section Part

/-!
# Collisions after clipping

Distinct seeds cost at most one in the product of two densities. For
each coinciding seed the clipping condition bounds one batch likelihood
by the threshold. Thus the loss in the second moment only depends on
the threshold and the probability of a seed coincidence.
-/

noncomputable section
namespace Bridge.Law
open Disclosure Finset
open scoped Classical BigOperators

variable {I G R U : Type} [Fintype I] [Fintype R] [Fintype G]
  [DecidableEq G] [DecidableEq U] {p l H ε : ℝ} (P : Law R U p l) (d : I → G)

def pair (x : R) (u v : U) : ℝ :=
  if u = v then P.f x u else P.f x u * P.f x v / P.b x

theorem pair_nn (x : R) (u v : U) : 0 ≤ P.pair x u v := by
  unfold pair
  split
  · exact P.f_nn _ _
  · exact div_nonneg (mul_nonneg (P.f_nn _ _) (P.f_nn _ _)) (P.b_nn _)

theorem pair_mean (u v : U) : (𝔼 x, P.pair x u v) ≤ 1 := by
  by_cases h : u = v
  · simp [pair, h, P.f_mean]
  · simpa only [pair, if_neg h] using P.cross u v h

omit [Fintype G] in
theorem fiber_bound (hH : 0 ≤ H) (x : I → R) (u v : G → U) (hu : P.keep d H x u) (g : G) :
    (∏ i ∈ univ.filter (fun i => d i = g),
      P.f (x i) (u (d i)) * P.f (x i) (v (d i)) / P.b (x i)) ≤
    (if u g = v g then H else 1) *
      ∏ i ∈ univ.filter (fun i => d i = g), P.pair (x i) (u (d i)) (v (d i)) := by
  by_cases he : u g = v g
  · rw [if_pos he, prod_div_distrib, prod_mul_distrib]
    have he' : (∏ i ∈ univ.filter (fun i => d i = g), P.pair (x i) (u (d i)) (v (d i))) =
        ∏ i ∈ univ.filter (fun i => d i = g), P.f (x i) (v (d i)) := by
      exact prod_congr rfl fun i hi => by simp [pair, (mem_filter.mp hi).2, he]
    rw [he']
    have h := hu g
    have hn : 0 ≤ ∏ i ∈ univ.filter (fun i => d i = g), P.b (x i) :=
      prod_nonneg fun _ _ => P.b_nn _
    have hv : 0 ≤ ∏ i ∈ univ.filter (fun i => d i = g), P.f (x i) (v (d i)) :=
      prod_nonneg fun _ _ => P.f_nn _ _
    rcases hn.eq_or_lt with hb|hb
    · rw [← hb, div_zero]
      exact mul_nonneg hH hv
    rw [div_le_iff₀ hb, mul_right_comm H]
    exact mul_le_mul_of_nonneg_right h hv
  · rw [if_neg he, one_mul]
    exact le_of_eq (prod_congr rfl fun i hi => by simp [pair, (mem_filter.mp hi).2, he])

theorem cross_bound (hH : 0 ≤ H) (x : I → R) (u v : G → U) :
    P.cut d H x u * P.cut d H x v / P.base x ≤
      (∏ g, if u g = v g then H else 1) * ∏ i, P.pair (x i) (u (d i)) (v (d i)) := by
  have hn : 0 ≤ (∏ g, if u g = v g then H else 1) *
      ∏ i, P.pair (x i) (u (d i)) (v (d i)) := by
    exact mul_nonneg (prod_nonneg fun _ _ => by split <;> positivity)
      (prod_nonneg fun _ _ => P.pair_nn _ _ _)
  by_cases hu : P.keep d H x u
  · refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (P.cut_le d H x v) (P.cut_nn d H x u))
      (show 0 ≤ P.base x from prod_nonneg fun _ _ => P.b_nn _)) ?_
    rw [cut, if_pos hu, raw, raw, base, ← prod_mul_distrib, ← prod_div_distrib,
      ← prod_fiberwise univ d, ← prod_fiberwise univ d (fun i => P.pair (x i) (u (d i)) (v (d i))),
      ← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => prod_nonneg fun _ _ =>
      div_nonneg (mul_nonneg (P.f_nn _ _) (P.f_nn _ _)) (P.b_nn _))
      (fun g _ => P.fiber_bound d hH x u v hu g)
  · rw [cut, if_neg hu, zero_mul, zero_div]
    exact hn

variable [DecidableEq I]

theorem cross_mean (hH : 0 ≤ H) (u v : G → U) :
    (𝔼 x, P.cut d H x u * P.cut d H x v / P.base x) ≤
      ∏ g, if u g = v g then H else 1 := by
  refine le_trans (avg_le fun x => P.cross_bound d hH x u v) ?_
  rw [← mul_expect, avg_coords (fun i x => P.pair x (u (d i)) (v (d i)))]
  apply mul_le_of_le_one_right (prod_nonneg fun _ _ => by split <;> positivity)
  simpa only [prod_const_one] using prod_le_prod
    (f := fun i : I => 𝔼 x, P.pair x (u (d i)) (v (d i))) (g := fun _ => (1:ℝ))
    (s := univ) (fun _ _ => expect_nonneg fun _ _ => P.pair_nn _ _ _)
    (fun _ _ => P.pair_mean _ _)

variable [Fintype U] [Nonempty U]

private theorem seed_bound (H : ℝ) (u : U) :
    (𝔼 v, if u = v then H else 1) ≤ 1 + H / Fintype.card U := by
  refine le_trans (b := 𝔼 v : U, ((1:ℝ) + if u = v then H else 0)) ?_ ?_
  · apply avg_le
    intro v
    split <;> linarith
  rw [expect_add_distrib, Fintype.expect_const]
  simp only [Fintype.expect_eq_sum_div_card, sum_ite_eq, mem_univ, ite_true, le_refl]

private theorem seed_product (hH : 0 ≤ H) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hs : (Fintype.card G : ℝ) * (H / Fintype.card U) ≤ ε/2) (u : G → U) :
    (𝔼 v : G → U, ∏ g, if u g = v g then H else 1) ≤ 1 + ε := by
  rw [avg_coords (fun g v => if u g = v then H else 1)]
  refine le_trans ?_ (power_small (by positivity) he he' _ hs)
  rw [← card_univ (α := G), ← prod_const]
  exact prod_le_prod (fun _ _ => expect_nonneg fun _ _ => by split <;> positivity)
    (fun _ _ => seed_bound H _)

theorem cut_second (hH : 0 ≤ H) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hs : (Fintype.card G : ℝ) * (H / Fintype.card U) ≤ ε/2) :
    (𝔼 x, (𝔼 u, P.cut d H x u)^2 / P.base x) ≤ 1 + ε := by
  simp only [pow_two, Fintype.expect_mul_expect, expect_div]
  rw [expect_comm]
  apply avg_bound
  intro u
  rw [expect_comm]
  exact le_trans (avg_le fun v => P.cross_mean d hH u v) (seed_product hH he he' hs u)

end Bridge.Law

end

end Part

/- Bridge.Batch -/
section Part

/-!
# A comparison for one location with a power moment

After clipping, we compare the second moment with the reference density.
The two error terms are the discarded mass and the seed collisions.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

structure Accuracy (groups seeds : ℕ) (C p H ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  threshold : 0 < H
  tail : (groups:ℝ) * (Real.exp C / H^(p-1)) ≤ ε^2/8
  collision : (groups:ℝ) * (H / seeds) ≤ ε^2/16

variable {X : Type} [Fintype X] {ε : ℝ}

theorem clipped_compare {a c b : X → ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hb : ∀ x, 0 ≤ b x) (hz : ∀ x, b x = 0 → c x = 0)
    (hma : (𝔼 x, a x) = 1) (hmb : (𝔼 x, b x) = 1)
    (hle : ∀ x, c x ≤ a x)
    (hl : (𝔼 x, (a x - c x)) ≤ ε^2/8)
    (hc : (𝔼 x, (c x)^2 / b x) ≤ 1 + ε^2/8) :
    (𝔼 x, |a x - b x|) ≤ ε := by
  have hh := avg_le (fun x => point_chi (t := ε/2) (hb x) (hz x))
  rw [← mul_expect, expect_add_distrib, expect_sub_distrib, ← mul_expect,
    ← mul_expect, hmb] at hh
  have tri := avg_le (fun x => abs_sub_le (a x) (c x) (b x))
  simp_rw [fun x => abs_of_nonneg (sub_nonneg.mpr (hle x)), expect_add_distrib] at tri
  have h' := mul_le_mul_of_nonneg_left hl he.le
  rw [expect_sub_distrib, hma] at hl h' tri
  apply le_of_mul_le_mul_left _ he
  linarith [sq_nonneg ε, mul_le_mul_of_nonneg_left tri he.le,
    mul_le_mul_of_nonneg_right he' (sq_nonneg ε)]

namespace Law

variable {I G R U : Type} [Fintype I] [Fintype R] [Fintype G] [Fintype U]
  [DecidableEq G] [DecidableEq U] [DecidableEq I] [Nonempty U]
  {p l C H : ℝ} (P : Law R U p l) (d : I → G)

theorem compare (hp : 1 < p) (hl : 0 ≤ l)
    (hc : ∀ g, ((univ.filter fun i => d i = g).card : ℝ) * l ≤ C)
    (ha : Accuracy (Fintype.card G) (Fintype.card U) C p H ε) :
    (𝔼 x, |(𝔼 u, P.raw d x u) - P.base x|) ≤ ε := by
  refine clipped_compare (c := fun x => 𝔼 u, P.cut d H x u) ha.pos ha.small
    (fun _ => prod_nonneg fun _ _ => P.b_nn _) ?_ ?_ ?_
    (fun _ => avg_le fun _ => P.cut_le _ _ _ _) ?_
    (P.cut_second d ha.threshold.le (by positivity) (by nlinarith [ha.pos, ha.small]) ?_)
  · intro x hx
    obtain ⟨i,hi,he⟩ := prod_eq_zero_iff.mp hx
    apply expect_eq_zero
    intro u _
    unfold cut
    split
    · exact prod_eq_zero hi (P.support _ he _)
    · rfl
  · rw [expect_comm]
    have hm (u : G → U) : (𝔼 x, P.raw d x u) = 1 := by
      unfold raw
      rw [avg_coords (fun i x => P.f x (u (d i)))]
      simp only [P.f_mean, prod_const_one]
    simp only [hm, Fintype.expect_const]
  · unfold base
    rw [avg_coords (fun _ x => P.b x)]
    simp only [P.b_mean, prod_const_one]
  · simp_rw [← expect_sub_distrib]
    rw [expect_comm]
    exact avg_bound fun u => (P.loss_mean d hp ha.threshold hl hc u).trans ha.tail
  · linarith [ha.collision]

end Law
end Bridge

end

end Part

/- Bridge.Channel -/
section Part

/-!
# Affine seeds with a local power bound

The environment, output word and affine map together are one slot.
Single tickets are uniform and two distinct seeds produce independent
tickets. We need the power bound only after averaging the environment.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

variable {X Z W I G : Type} [Fintype X] [Fintype Z] [Fintype W]
  [Fintype I] [Fintype G] {p l l' H C ε : ℝ} {k t : ℕ}

theorem power_bound (a b : X → ℝ) (hp : p ∈ Set.Ioc (1:ℝ) 2)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (ma : (𝔼 x, a x) = 1) (mb : (𝔼 x, b x) = 1)
    (hl : (𝔼 x, |a x - b x|^p / (b x)^(p-1)) ≤ l) :
    (𝔼 x, (a x)^p / (b x)^(p-1)) ≤ 1 + l := by
  refine le_trans (avg_le fun x => rpow_density hp (ha x) (hb x)) ?_
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect,
    expect_sub_distrib, ma, mb]
  linarith

variable [Nonempty Z]

theorem channel_compare [DecidableEq G] [DecidableEq I] (d : I → G)
    (q : Channel Z W t l') (hp : p ∈ Set.Ioc (1:ℝ) 2) (hl : 0 ≤ l)
    (hv : (𝔼 z, 𝔼 w, 𝔼 v, |q.a z v w - q.b z w| ^ p / (q.b z w)^(p-1)) ≤ l)
    (hc : ∀ g, ((univ.filter fun i => d i = g).card : ℝ) * l ≤ C)
    (ha : Accuracy (Fintype.card G) (Fintype.card (Seed k)) C p H ε) :
    (𝔼 z : I → Z, 𝔼 w : I → W, 𝔼 r : I → Gen k t,
       |(𝔼 u : G → Seed k, ∏ i, q.a (z i) (ticket (r i) (u (d i))) (w i)) -
          ∏ i, q.b (z i) (w i)|) ≤ ε := by
  let f (x : Z × W × Gen k t) (u : Seed k) := q.a x.1 (ticket x.2.2 u) x.2.1
  let b (x : Z × W × Gen k t) := q.b x.1 x.2.1
  have fm (u : Seed k) : (𝔼 x, f x u) = 1 := by
    simp only [f, avg_product (I := Z), avg_product (I := W)]
    refine (avg_ext (g := fun _ => 1) ?_).trans (Fintype.expect_const _)
    intro z
    rw [expect_comm]
    simp only [q.norm, Fintype.expect_const]
  have bm : (𝔼 x, b x) = 1 := by
    simp only [avg_product, b, Fintype.expect_const, q.b_norm]
  have mm (u v : Seed k) (h : u ≠ v) :
      (𝔼 x, f x u * f x v / b x) ≤ 1 := by
    simp only [avg_product (I := Z), avg_product (I := W), f, b]
    simpa only [if_neg h] using q.cross u v
  have pm (u : Seed k) : (𝔼 x, (f x u)^p / (b x)^(p-1)) ≤ 1 + l := by
    refine power_bound (fun x => f x u) b hp (fun _ => q.nn _ _ _)
      (fun _ => q.b_nn _ _) (fm u) bm ?_
    have h (z : Z) (w : W) := ticket_uniform u
      (fun v => |q.a z v w - q.b z w| ^ p / (q.b z w)^(p-1))
    simp only [avg_product (I := Z), avg_product (I := W), f, b, h]
    exact hv
  let P : Law (Z × W × Gen k t) (Seed k) p l :=
    ⟨f,b,fun _ _ => q.nn _ _ _,fun _ => q.b_nn _ _,
      fun x hx _ => q.vanishes x.1 x.2.1 hx _,fm,bm,mm,pm⟩
  have h := P.compare d hp.1 hl hc ha
  rw [avg_pairs] at h
  simp_rw [avg_pairs (I := I) (A := W) (B := Gen k t)] at h
  exact h

end Bridge

end

end Part

/- Bridge.Hybrid -/
section Part

/-!
# Replacing independent tickets by one fixed design

Order the locations by increasing height. A local influence estimate
holds for any order within the same level. Each replacement costs the
specified accuracy in expected absolute error over the design.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

variable {J I W : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  [Fintype W] {k t : ℕ} {C p H ε : ℝ} {l : J → ℝ}

structure Valid (b : Batches J I) (C p : ℝ) (l : J → ℝ) (k : ℕ) (H ε : ℝ) : Prop where
  size : ∀ j g, ((univ.filter fun i => b.bucket j i = g).card : ℝ) * l j ≤ C
  accuracy : ∀ j, Accuracy (b.groups j) (Fintype.card (Seed k)) C p H ε
  total : (Fintype.card J : ℝ) * ε ≤ 1/10000

theorem hybrid [Nonempty W] (b : Batches J I) (height : J → ℕ)
    (f : Draw J t → W → ℝ) (hn : ∀ z w, 0 ≤ f z w) (hm : ∀ z, (𝔼 w, f z w) = 1)
    (hp : p ∈ Set.Ioc (1:ℝ) 2) (hl : ∀ j, 0 ≤ l j)
    (hv : ∀ E j, j ∉ E → (∀ i, height i < height j → i ∈ E) → influence p f E j ≤ l j)
    (hb : Valid b C p l k H ε) :
    (𝔼 q : Design J I k t, 𝔼 w,
      |b.joint f q w - ∏ i : I, 𝔼 z, f z (w i)|) ≤ 1/10000 := by
  let g (E : Finset J) := 𝔼 q : Design J I k t, 𝔼 w,
      |b.joint f q w - b.joint (mix f E) q w|
  have empty : g ∅ = 0 := by
    have h : mix f ∅ = f := by funext z w; simp [mix]
    simp [g, h]
  have step (E : Finset J) (j : J) (hj : j ∉ E)
      (hsml : ∀ i, height i < height j → i ∈ E) :
      g (insert j E) ≤ g E + ε := by
    let h := localChannel f hn hm E j hj (le_refl _)
    have hsj : Accuracy (Fintype.card (Fin (b.groups j))) (Fintype.card (Seed k)) C p H ε :=
      by simpa using hb.accuracy j
    have hpow : (𝔼 z, 𝔼 w, 𝔼 v, |h.a z v w - h.b z w| ^ p / (h.b z w)^(p-1)) ≤ l j := by
      have hh := hv E j hj hsml
      unfold influence at hh
      rw [← resample_const j (fun z : J → Bits t =>
        𝔼 w, |mix f E z w - mix f (insert j E) z w| ^ p / (mix f (insert j E) z w)^(p-1))] at hh
      simp_rw [mix_stable, expect_comm (univ : Finset (Bits t)) (univ : Finset W)] at hh
      exact hh
    have step' := b.step j (mix f E) (mix f (insert j E)) (mix_stable f E j)
      ε (channel_compare (b.bucket j) h hp (hl j) hpow (hb.size j) hsj)
    refine le_trans ?_ (add_le_add_right step' (g E))
    unfold g
    simp_rw [← expect_add_distrib]
    exact avg_le fun _ => avg_le fun _ => abs_sub_le _ _ _
  have full (q : Design J I k t) (w : I → W) :
      b.joint (mix f univ) q w = ∏ i : I, 𝔼 z, f z (w i) := by
    simp [Batches.joint, mix]
  have all := telescope height empty step
  unfold g at all
  simp_rw [full] at all
  exact all.trans hb.total

end Bridge

end

end Part

/- Bridge.Pulse -/
section Part

/-!
# Comparing independent pulses to the background

We use the pulsed distribution in the denominator of the second moment.
Its density dominates half the sum of the background density and the
pulse probability, so a truncated inverse estimate suffices.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

variable {I W : Type} [Fintype W] [Nonempty W] [Fintype I] [DecidableEq I] {r C η : ℝ}

theorem pulse_bound (hr : r ∈ Set.Ioc (0:ℝ) (1/2)) {x : ℝ} (hx : 0 ≤ x) :
    x^2 / blend r x ≤ x + r*(x-1) + r^2*(2*(x + (x+r)⁻¹)) := by
  have hr0 := hr.1
  have hr1 := hr.2
  have h : 0 < blend r x := add_pos_of_pos_of_nonneg hr0
    (mul_nonneg (by linarith) hx)
  have he : x^2 / blend r x = x + r*(x-1) + r^2*((x-1)^2 / blend r x) := by
    field_simp
    unfold blend
    ring
  rw [he]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) _
  have hh : x+r ≤ 2*blend r x := by unfold blend; nlinarith
  rw [div_le_iff₀ h, mul_comm 2 (x+_), mul_assoc]
  refine le_trans (b := (x + (x+r)⁻¹)*(x+r)) ?_
    (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [add_mul, inv_mul_cancel₀ (by positivity)]
  nlinarith

theorem independent (f : W → ℝ) (hf : ∀ w, 0 ≤ f w)
    (hm : (𝔼 w, f w) = 1) (hi : (𝔼 w, (f w + r)⁻¹) ≤ C)
    (hC : 1 ≤ C) (hr : r ∈ Set.Ioc (0:ℝ) (1/2))
    (ht : (Fintype.card I : ℝ) * (r^2 * (2*(C+1))) ≤ (1/5000:ℝ)^2/2) :
    (𝔼 w : I → W, |(∏ i, f (w i)) - ∏ i, blend r (f (w i))|) ≤ 1/5000 := by
  have hC0 : 0 ≤ C := by linarith
  have hb (w : W) : 0 < blend r (f w) := add_pos_of_pos_of_nonneg hr.1
    (mul_nonneg (by linarith [hr.2]) (hf w))
  have step : (𝔼 w, f w ^ 2 / blend r (f w)) ≤ 1 + r^2 * (2*(C+1)) := by
    refine le_trans (avg_le fun w => pulse_bound hr (hf w)) ?_
    simp only [expect_add_distrib, ← mul_expect, expect_sub_distrib,
      Fintype.expect_const, hm]
    nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg r)]
  apply chi_bound (by norm_num) (fun w => prod_nonneg fun _ _ => (hb _).le)
  · intro w hw
    exact ((prod_pos (fun i (_ : i ∈ (univ : Finset I)) => hb (w i))).ne' hw).elim
  · rw [avg_coords (fun (_ : I) w => f w)]
    simp only [hm, prod_const_one]
  · rw [avg_coords (fun (_ : I) w => blend r (f w))]
    simp only [blend_avg, hm, blend_one, prod_const_one]
  simp only [← prod_pow, ← prod_div_distrib]
  rw [avg_coords (fun (_ : I) w => f w^2 / blend r (f w)), prod_const, card_univ]
  exact (pow_le_pow_left₀ (expect_nonneg fun w _ => div_nonneg (sq_nonneg _) (hb w).le)
    step _).trans (power_small (by positivity)
      (by norm_num) (by norm_num) _ ht)

end Bridge

end

end Part

/- Bridge.Pairwise -/
section Part

/-! # The untruncated second moment for affine sampling

For each group, two independent seeds coincide with probability 2⁻ᵏ.
A coincidence costs at most exp(C), while unequal seeds give independent
tickets. We average the discrepancy over public affine maps. A reference
density may vanish, in which case every corresponding conditional density
also vanishes.
-/

noncomputable section
namespace Bridge.Pairwise

open Disclosure Finset
open scoped Classical BigOperators

variable {I G R U Z W J : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype R] [Fintype U] [DecidableEq U] [Nonempty U] [Fintype Z] [Nonempty Z]
  [Fintype W] [Fintype J] [DecidableEq J] {l C ε : ℝ} {k t : ℕ}

omit [DecidableEq I] [Fintype G] in
/-- Derive the group hypothesis from a common upper bound S on group sizes. -/
theorem group_cost (d : I → G) {S : ℕ} (hS : 0 < S)
    (hd : ∀ g, (univ.filter fun i => d i = g).card ≤ S) (hl : 0 ≤ l) (hv : l ≤ C / S) :
    ∀ g, ((univ.filter fun i => d i = g).card : ℝ) * l ≤ C := by
  intro g
  calc
    _ ≤ (S : ℝ) * l := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd g)) hl
    _ ≤ C := by rw [mul_comm]; exact (le_div_iff₀ (by positivity : 0 < (S : ℝ))).mp hv

omit [DecidableEq I] in
private theorem collisions (d : I → G) (hl : 0 ≤ l)
    (hc : ∀ g, ((univ.filter fun i => d i = g).card : ℝ) * l ≤ C) (u : G → U) :
    (𝔼 v : G → U, ∏ i : I, if u (d i) = v (d i) then 1 + l else 1) ≤
      (1 + Real.exp C / Fintype.card U) ^ Fintype.card G := by
  let size (g : G) := (univ.filter fun i => d i = g).card
  have he (v : G → U) :
      (∏ i : I, if u (d i) = v (d i) then 1 + l else 1) =
        ∏ g : G, (if u g = v g then 1 + l else 1) ^ size g := by
    rw [← prod_fiberwise univ d]
    refine prod_congr rfl fun g _ => ?_
    unfold size
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  simp_rw [he]
  rw [avg_coords (fun g v => (if u g = v then 1 + l else 1) ^ size g),
    ← card_univ (α := G), ← prod_const]
  refine prod_le_prod ?_ fun g _ => one_bucket (size g) hl (hc g) (u g)
  exact fun _ _ => expect_nonneg fun _ _ => by split <;> positivity

private theorem raw (d : I → G) (f : R → U → ℝ) (b : R → ℝ)
    (hf : ∀ x u, 0 ≤ f x u) (hb : ∀ x, 0 ≤ b x)
    (hz : ∀ x, b x = 0 → ∀ u, f x u = 0)
    (hm : ∀ u, (𝔼 x, f x u) = 1) (hm' : (𝔼 x, b x) = 1)
    (hl : 0 ≤ l) (hv : ∀ u v, (𝔼 x, f x u * f x v / b x) ≤ if u = v then 1 + l else 1)
    (hc : ∀ g, ((univ.filter fun i => d i = g).card : ℝ) * l ≤ C) :
    (𝔼 x : I → R, (compressed d f x - ∏ i, b (x i)) ^ 2 / ∏ i, b (x i)) ≤
      (1 + Real.exp C / Fintype.card U) ^ Fintype.card G - 1 := by
  have h₂ : (𝔼 x : I → R, compressed d f x ^ 2 / ∏ i, b (x i)) ≤
      (1 + Real.exp C / Fintype.card U) ^ Fintype.card G := by
    rw [second_moment]
    refine avg_bound fun u => le_trans ?_ (collisions d hl hc u)
    exact avg_le fun _ => prod_le_prod
      (fun _ _ => expect_nonneg fun x _ => div_nonneg (mul_nonneg (hf _ _) (hf _ _)) (hb x))
      (fun _ _ => hv _ _)
  have h₁ : (𝔼 x, compressed d f x) = 1 := by
    unfold compressed
    rw [expect_comm]
    have h (u : G → U) : (𝔼 x : I → R, ∏ i, f (x i) (u (d i))) = 1 := by
      rw [avg_coords (fun i x => f x (u (d i)))]
      simp only [hm, prod_const_one]
    simp only [h, Fintype.expect_const]
  have h₀ : (𝔼 x : I → R, ∏ i, b (x i)) = 1 := by
    rw [avg_coords (fun _ x => b x)]
    simp only [hm', prod_const_one]
  have he (x : I → R) :
      (compressed d f x - ∏ i, b (x i)) ^ 2 / ∏ i, b (x i) =
      compressed d f x ^ 2 / (∏ i, b (x i)) - 2 * compressed d f x + ∏ i, b (x i) := by
    by_cases h : (∏ i, b (x i)) = 0
    · obtain ⟨i, hi, hi'⟩ := prod_eq_zero_iff.mp h
      have ha : compressed d f x = 0 :=
        expect_eq_zero fun _ _ => prod_eq_zero hi (hz _ hi' _)
      simp [h, ha]
    · field_simp
      ring
  simp_rw [he, expect_add_distrib, expect_sub_distrib, ← mul_expect, h₁, h₀]
  linarith

/-- Chi-squared divergence for all groups of one channel at once, averaged
over independent environments z and independent affine maps r. -/
theorem channel (d : I → G) (q : Channel Z W t l) (hl : 0 ≤ l)
    (hc : ∀ g, ((univ.filter fun i => d i = g).card : ℝ) * l ≤ C) :
    (𝔼 z : I → Z, 𝔼 w : I → W, 𝔼 r : I → Gen k t,
      ((𝔼 u : G → Seed k, ∏ i, q.a (z i) (ticket (r i) (u (d i))) (w i)) -
        ∏ i, q.b (z i) (w i)) ^ 2 / ∏ i, q.b (z i) (w i)) ≤
      (1 + Real.exp C / 2 ^ k) ^ Fintype.card G - 1 := by
  let f (x : Z × W × Gen k t) (u : Seed k) := q.a x.1 (ticket x.2.2 u) x.2.1
  let b (x : Z × W × Gen k t) := q.b x.1 x.2.1
  have fm (u : Seed k) : (𝔼 x, f x u) = 1 := by
    simp only [f, avg_product (I := Z), avg_product (I := W)]
    refine (avg_ext (g := fun _ => 1) ?_).trans (Fintype.expect_const _)
    intro z
    rw [expect_comm]
    simp only [q.norm, Fintype.expect_const]
  have bm : (𝔼 x, b x) = 1 := by
    simp only [avg_product, b, Fintype.expect_const, q.b_norm]
  have h (u v : Seed k) :
      (𝔼 x, f x u * f x v / b x) ≤ if u = v then 1 + l else 1 := by
    simp only [avg_product (I := Z), avg_product (I := W), f, b]
    exact q.cross u v
  have hh := raw d f b (fun _ _ => q.nn _ _ _) (fun _ => q.b_nn _ _)
    (fun x hx _ => q.vanishes x.1 x.2.1 hx _) fm bm hl h hc
  rw [avg_pairs, card_seed, Nat.cast_pow, Nat.cast_ofNat] at hh
  simp_rw [avg_pairs (I := I) (A := W) (B := Gen k t)] at hh
  exact hh

section Transfer

variable (b : Batches J I) (j : J) (a c : Draw J t → W → ℝ)

private def loss (z : I → Draw J t) (w : I → W) (r : I → Gen k t) : ℝ :=
  (b.delta j a c z w r) ^ 2 / ∏ i, c (z i) (w i)

omit [Fintype W] in
/-- Keep all seeds fixed. The current affine maps can be refreshed because
the current tickets in z are ignored by both terms. The remaining tickets
then become an independent array upon averaging the other maps. -/
private theorem fresh (hc : ∀ z l w, c (Function.update z j l) w = c z w)
    (u : b.Seeds k) (w : I → W) :
    (𝔼 q : Design J I k t, loss b j a c (b.draw q u) w (q j)) =
      𝔼 z : I → Draw J t, 𝔼 r : I → Gen k t, loss b j a c z w r := by
  have he (q : Design J I k t) (r : I → Gen k t) :
      loss b j a c (b.draw (Function.update q j r) u) w (Function.update q j r j) =
        loss b j a c (b.draw q u) w r := by
    rw [loss, b.delta_update j a c hc]
    simp only [loss, b.draw_replace, hc]
  rw [← resample_const j (fun q : Design J I k t => loss b j a c (b.draw q u) w (q j))]
  simp_rw [he]
  exact b.draw_uniform u fun z => 𝔼 r : I → Gen k t, loss b j a c z w r

private theorem average_design (hn : ∀ z w, 0 ≤ c z w)
    (hz : ∀ z w, c z w = 0 → ∀ v, a (Function.update z j v) w = 0)
    (hc : ∀ z l w, c (Function.update z j l) w = c z w) :
    (𝔼 q : Design J I k t, 𝔼 w, (b.joint a q w - b.joint c q w) ^ 2 / b.joint c q w) ≤
      𝔼 z : I → Draw J t, 𝔼 w, 𝔼 r : I → Gen k t, loss b j a c z w r := by
  have h (q : Design J I k t) (w : I → W) :
      (b.joint a q w - b.joint c q w) ^ 2 / b.joint c q w ≤
        𝔼 u : b.Seeds k, loss b j a c (b.draw q u) w (q j) := by
    rw [b.joint_sub j a c]
    refine Tree.avg_sq_div (fun u => b.delta j a c (b.draw q u) w (q j))
      (fun u => ∏ i, c (b.draw q u i) (w i)) (fun _ => prod_nonneg fun _ _ => hn _ _) ?_
    intro u hu
    unfold Batches.delta
    rw [hu, sub_zero]
    obtain ⟨i, hi, hi'⟩ := prod_eq_zero_iff.mp hu
    exact expect_eq_zero fun _ _ => prod_eq_zero hi (hz _ _ hi' _)
  refine (avg_le fun q => avg_le fun w => h q w).trans ?_
  rw [expect_comm]
  simp_rw [expect_comm (univ : Finset (Design J I k t)) (univ : Finset (b.Seeds k))]
  rw [expect_comm]
  apply avg_bound
  intro u
  simp_rw [fresh b j a c hc u]
  rw [expect_comm]

end Transfer

theorem influence_two (f : Draw J t → W → ℝ) (E : Finset J) (j : J) :
    influence 2 f E j = oneStep f E j := by
  simp only [influence, oneStep, Real.rpow_two, sq_abs,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]

/-- At one location compare the actual mixtures over all seeds, with the
same public design on the two sides. The previous locations E have already
been averaged. Only the local influence averaged over the environment is used. -/
theorem location (b : Batches J I) (f : Draw J t → W → ℝ)
    (hn : ∀ z w, 0 ≤ f z w) (hm : ∀ z, (𝔼 w, f z w) = 1)
    (E : Finset J) (j : J) (hj : j ∉ E) (hl : 0 ≤ l) (hv : influence 2 f E j ≤ l)
    (hc : ∀ g, ((univ.filter fun i => b.bucket j i = g).card : ℝ) * l ≤ C) :
    (𝔼 q : Design J I k t, 𝔼 w,
      (b.joint (mix f E) q w - b.joint (mix f (insert j E)) q w) ^ 2 /
        b.joint (mix f (insert j E)) q w) ≤
      (1 + Real.exp C / 2 ^ k) ^ b.groups j - 1 := by
  rw [influence_two] at hv
  let a := localChannel f hn hm E j hj hv
  refine (average_design b j (mix f E) (mix f (insert j E)) a.b_nn a.vanishes
    (mix_stable f E j)).trans ?_
  have h := channel (k := k) (b.bucket j) a hl hc
  rw [Fintype.card_fin] at h
  exact h

section Shifts

variable [AddGroup W]

/-- At each fixed design a common translation is a permutation of all the
label words. The translation can therefore depend on all public maps. -/
theorem shifted_mean (s : Design J I k t → I → W) (f : Design J I k t → (I → W) → ℝ) :
    (𝔼 q, 𝔼 w, f q (w + s q)) = 𝔼 q, 𝔼 w, f q w :=
  avg_ext fun q => avg_shift (s q) (f q)

theorem location_shift (b : Batches J I) (f : Draw J t → W → ℝ)
    (hn : ∀ z w, 0 ≤ f z w) (hm : ∀ z, (𝔼 w, f z w) = 1)
    (E : Finset J) (j : J) (hj : j ∉ E) (hl : 0 ≤ l) (hv : influence 2 f E j ≤ l)
    (hc : ∀ g, ((univ.filter fun i => b.bucket j i = g).card : ℝ) * l ≤ C)
    (s : Design J I k t → I → W) :
    (𝔼 q, 𝔼 w, (b.joint (mix f E) q (w + s q) -
        b.joint (mix f (insert j E)) q (w + s q)) ^ 2 /
        b.joint (mix f (insert j E)) q (w + s q)) ≤
      (1 + Real.exp C / 2 ^ k) ^ b.groups j - 1 := by
  rw [shifted_mean s (fun q w => (b.joint (mix f E) q w -
    b.joint (mix f (insert j E)) q w) ^ 2 / b.joint (mix f (insert j E)) q w)]
  exact location b f hn hm E j hj hl hv hc

/-- Sum the untruncated L¹ comparison over all locations. This is the
second-moment hybrid with the influence convention of the staged tree.
Every translation is fixed given the design and public data, independently
of the private seeds still being averaged. -/
theorem hybrid (b : Batches J I) (height : J → ℕ) (f : Draw J t → W → ℝ)
    (hn : ∀ z w, 0 ≤ f z w) (hm : ∀ z, (𝔼 w, f z w) = 1)
    (L : J → ℝ) (hl : ∀ j, 0 ≤ L j)
    (hv : ∀ E j, j ∉ E → (∀ i, height i < height j → i ∈ E) → influence 2 f E j ≤ L j)
    (hc : ∀ j g, ((univ.filter fun i => b.bucket j i = g).card : ℝ) * L j ≤ C)
    (he : 0 < ε) (he' : ε ≤ 1) (hs : ∀ j, (b.groups j : ℝ) * (Real.exp C / 2 ^ k) ≤ ε^2/2)
    (s : Design J I k t → I → W) :
    (𝔼 q, 𝔼 w, |b.joint f q (w + s q) - ∏ i : I, 𝔼 z, f z ((w + s q) i)|) ≤
      Fintype.card J * ε := by
  rw [shifted_mean s (fun q w => |b.joint f q w - ∏ i : I, 𝔼 z, f z (w i)|)]
  refine Disclosure.hybrid b height f hn hm L hl ?_ hc he he' ?_
  · simpa only [influence_two] using hv
  · simpa only [card_seed, Nat.cast_pow, Nat.cast_ofNat] using hs

/-- A single design works for both secret values and every public translation.
Choose it using only the two untranslated discrepancies. -/
theorem fixed_design (b : Batches J I) (height : J → ℕ)
    (f : Bool → Draw J t → W → ℝ) (hn : ∀ a z w, 0 ≤ f a z w)
    (hm : ∀ a z, (𝔼 w, f a z w) = 1) (L : J → ℝ) (hl : ∀ j, 0 ≤ L j)
    (hv : ∀ a E j, j ∉ E → (∀ i, height i < height j → i ∈ E) →
      influence 2 (f a) E j ≤ L j)
    (hc : ∀ j g, ((univ.filter fun i => b.bucket j i = g).card : ℝ) * L j ≤ C)
    (he : 0 < ε) (he' : ε ≤ 1) (hs : ∀ j, (b.groups j : ℝ) * (Real.exp C / 2 ^ k) ≤ ε^2/2) :
    ∃ q : Design J I k t, ∀ a : Bool, ∀ s : I → W,
      (𝔼 w, |b.joint (f a) q (w + s) - ∏ i : I, 𝔼 z, f a z ((w + s) i)|) ≤
        2 * (Fintype.card J * ε) := by
  let err (a : Bool) (q : Design J I k t) :=
    𝔼 w, |b.joint (f a) q w - ∏ i : I, 𝔼 z, f a z (w i)|
  have h (a : Bool) : (𝔼 q, err a q) ≤ Fintype.card J * ε := by
    simpa only [add_zero] using
      hybrid b height (f a) (hn a) (hm a) L hl (hv a) hc he he' hs (fun _ => 0)
  have both : (𝔼 q, (err false q + err true q)) ≤ 2 * (Fintype.card J * ε) := by
    rw [expect_add_distrib, two_mul]
    exact add_le_add (h false) (h true)
  obtain ⟨q, _, hq⟩ := exists_le_of_expect_le univ_nonempty both
  refine ⟨q, fun a s => ?_⟩
  rw [avg_shift s (fun w => |b.joint (f a) q w - ∏ i : I, 𝔼 z, f a z (w i)|)]
  have nn (a : Bool) : 0 ≤ err a q := expect_nonneg fun _ _ => abs_nonneg _
  change err a q ≤ _
  cases a
  · exact (le_add_of_nonneg_right (nn true)).trans hq
  · exact (le_add_of_nonneg_left (nn false)).trans hq

end Shifts

end Bridge.Pairwise

end

end Part

/- Bridge.Privacy -/
section Part

/-!
# One public design for all rows, addresses and secrets

At the second moment we use the affine seed-pair comparison directly.
For other powers we use the clipped comparison. We choose a single
design good at rates zero and r. The independent distributions are close by
the truncated inverse bound.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

variable {J W I : Type} [Fintype W] [Nonempty W] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I] {t k : ℕ} {P : Model J W t} {C η p r H ε : ℝ}
  {height : J → ℕ} {l : J → ℝ}

private theorem pairwise_accuracy {g M : ℕ} (a : Accuracy g M C 2 H ε) :
    (g:ℝ) * (Real.exp C / M) ≤ ε^2/2 := by
  by_cases hg : g = 0
  · rw [hg, Nat.cast_zero, zero_mul]
    positivity
  have hg' : 1 ≤ (g:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hg
  have h := a.tail
  rw [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one] at h
  have hH := a.threshold
  have he : Real.exp C / H ≤ 1 :=
    (le_mul_of_one_le_left (by positivity) hg').trans
      (h.trans (by nlinarith [a.small,a.pos]))
  have he' : Real.exp C ≤ H := (div_le_one hH).mp he
  refine le_trans (b := (g:ℝ) * (H / M))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he' (by positivity))
      (by positivity)) ?_
  exact a.collision.trans (by nlinarith [sq_nonneg ε])

theorem signal_compare (hp : Bounds P C η) (hv : Privacy P C p r height l)
    {r' : ℝ} (hr : r' ∈ Set.Ico (0:ℝ) 1) (b : Batches J I) (hb : Valid b C p l k H ε) :
    (𝔼 q : Design J I k t, 𝔼 w : I → Full W,
      |b.joint (P.signal r' 1) q w - ∏ i : I, 𝔼 z, P.signal r' 1 z (w i)|) ≤ 1/10000 := by
  have hn : ∀ z w, 0 ≤ P.signal r' 1 z w :=
    fun z w => blend_nn ⟨hr.1,hr.2.le⟩ (hp.nonneg _ _ _)
  have he : ∀ E j, j ∉ E → (∀ i, height i < height j → i ∈ E) →
      influence p (P.signal r' 1) E j ≤ l j :=
    fun E j hj hs => (influence_blend hv.power.1 hr (P.density 1) (hp.nonneg _) E j hj).trans
      (hv.step E j hj hs)
  by_cases h : p = 2 ∧ Nonempty J
  · obtain ⟨rfl,⟨j⟩⟩ := h
    have a := hb.accuracy j
    refine le_trans (Disclosure.hybrid b height _ hn (signal_mean hp _ _) l hv.nonneg ?_
      hb.size a.pos a.small fun i => pairwise_accuracy (hb.accuracy i)) hb.total
    simpa only [Pairwise.influence_two] using he
  · exact hybrid b height _ hn (signal_mean hp _ _) hv.power hv.nonneg he hb

def Model.reference (P : Model J W t) (r : ℝ) (w : I → Full W) : ℝ :=
  ∏ i, 𝔼 z, P.signal r 1 z (w i)

def approxError (P : Model J W t) (r : ℝ) (b : Batches J I) (q : Design J I k t) : ℝ :=
  𝔼 w : I → Full W, |b.joint (P.signal r 1) q w - P.reference r w|

theorem reference_private (hp : Bounds P C η) (hv : Privacy P C p r height l)
    (ht : (Fintype.card I : ℝ) * (r^2 * (2*(C+1))) ≤ (1/5000:ℝ)^2/2) :
    (𝔼 w : I → Full W, |P.reference 0 w - P.reference r w|) ≤ 1/5000 := by
  have hm : (𝔼 w, 𝔼 z, P.density 1 z w) = 1 := by
    rw [expect_comm]
    simp only [hp.avg, Fintype.expect_const]
  simp only [Model.reference, Model.signal, blend_avg, blend_zero]
  exact independent (fun w : Full W => 𝔼 z, P.density 1 z w)
    (fun _ => expect_nonneg fun _ _ => hp.nonneg _ _ _) hm hv.inverse hp.one_le hv.rate ht

theorem private_design (hp : Bounds P C η) (hv : Privacy P C p r height l)
    (b : Batches J I) (hb : Valid b C p l k H ε)
    (ht : (Fintype.card I : ℝ) * (r^2 * (2*(C+1))) ≤ (1/5000:ℝ)^2/2) :
    ∃ q : Design J I k t,
      (𝔼 w : I → Full W, |b.joint (P.signal 0 1) q w - b.joint (P.signal r 1) q w|) ≤
        1/1000 := by
  have h : (𝔼 q : Design J I k t, (approxError P 0 b q + approxError P r b q))
      ≤ 1/10000 + 1/10000 := by
    rw [expect_add_distrib]
    exact add_le_add (signal_compare hp hv (by constructor <;> norm_num) b hb)
      (signal_compare hp hv ⟨hv.rate.1.le, by linarith [hv.rate.2]⟩ b hb)
  obtain ⟨q,_,h⟩ := exists_le_of_expect_le univ_nonempty h
  refine ⟨q,?_⟩
  have br (w : I → Full W) :
      |b.joint (P.signal 0 1) q w - b.joint (P.signal r 1) q w| ≤
      |b.joint (P.signal 0 1) q w - P.reference 0 w| +
      |b.joint (P.signal r 1) q w - P.reference r w| +
      |P.reference 0 w - P.reference r w| := by
    have h1 := abs_sub_le (b.joint (P.signal 0 1) q w) (P.reference 0 w)
      (b.joint (P.signal r 1) q w)
    have h2 := abs_sub_le (P.reference 0 w) (P.reference r w) (b.joint (P.signal r 1) q w)
    rw [abs_sub_comm (P.reference r w)] at h2
    linarith
  have hp' := reference_private hp hv ht
  have le := avg_le br
  simp only [expect_add_distrib] at le
  unfold approxError at h
  linarith

/-- The selected design works simultaneously under every common
translation. This includes every address and every publication of Bob's masked blocks. -/
theorem private_design_shift [AddCommGroup W] (hp : Bounds P C η)
    (hv : Privacy P C p r height l) (b : Batches J I) (hb : Valid b C p l k H ε)
    (ht : (Fintype.card I : ℝ) * (r^2 * (2*(C+1))) ≤ (1/5000:ℝ)^2/2) :
    ∃ q : Design J I k t, ∀ v : I → Full W,
      (𝔼 w : I → Full W,
        |b.joint (P.signal 0 1) q (w+v) - b.joint (P.signal r 1) q (w+v)|) ≤ 1/1000 := by
  obtain ⟨q,hq⟩ := private_design hp hv b hb ht
  refine ⟨q, fun v => ?_⟩
  exact (Disclosure.avg_shift v
    (fun z => |b.joint (P.signal 0 1) q z - b.joint (P.signal r 1) q z|)).trans_le hq

end Bridge

end

end Part

/- Bridge.Switch -/
section Part

/-!
# Sampling the common prefix choice

Each control contains the batch seeds and one prefix decision per slot.
The expected number of constrained bits is bounded even when a rare
choice constrains nearly every path.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

variable {J W I : Type} {t k : ℕ} {P : Model J W t} {C η r : ℝ}

abbrev Control (b : Batches J I) (k : ℕ) := b.Seeds k × (I → Bool)

namespace Model

def flag (P : Model J W t) (D : Draw J t) (a : Bool) : ℝ :=
  if a then P.skip D else 1 - P.skip D

def fixed (P : Model J W t) (θ : F) (D : Draw J t) (a : Bool) (w : Full W) : ℝ :=
  if a then P.suffix (θ - w.1) D w.2 else Tree.stop w.1

def cost (P : Model J W t) (D : Draw J t) (a : Bool) : ℕ := if a then P.count D else 1

theorem flag_sum (P : Model J W t) (D : Draw J t) : ∑ a, P.flag D a = 1 := by
  rw [Fintype.sum_bool]
  simp [flag]

theorem flag_mix (P : Model J W t) (θ : F) (D : Draw J t) (w : Full W) (r : ℝ) :
    (∑ a, P.flag D a * blend r (P.fixed θ D a w)) = P.signal r θ D w := by
  rw [Fintype.sum_bool]
  simp only [flag, fixed, signal, density, blend, Bool.false_eq_true, ↓reduceIte]
  ring

variable [Fintype W]

theorem flag_nn (hp : Bounds P C η) (D : Draw J t) (a : Bool) : 0 ≤ P.flag D a := by
  cases a
  · exact sub_nonneg.mpr (hp.skip_range D).2
  · exact (hp.skip_range D).1

theorem fixed_nn (hp : Bounds P C η) (θ : F) (D : Draw J t) (a : Bool)
    (w : Full W) : 0 ≤ P.fixed θ D a w := by
  cases a
  · simp only [fixed, Tree.stop, Bool.false_eq_true, ↓reduceIte]; split <;> norm_num
  · exact hp.suffix_nonneg _ _ _

theorem fixed_avg [Nonempty W] (hp : Bounds P C η) (θ : F) (D : Draw J t) (a : Bool) :
    (𝔼 w, P.fixed θ D a w) = 1 := by
  rw [avg_product]
  cases a
  · simp only [fixed, Bool.false_eq_true, ↓reduceIte, Fintype.expect_const, stop_avg]
  · simp only [fixed, ↓reduceIte, hp.suffix_avg, Fintype.expect_const]

theorem fixed_bound (hp : Bounds P C η) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (θ : F) (D : Draw J t) (a : Bool) (w : Full W) :
    blend r (P.fixed θ D a w) ≤ 2 ^ P.cost D a := by
  have ha := hr.1
  have hb := hr.2
  cases a
  · simp only [blend, fixed, Tree.stop, cost, Bool.false_eq_true, ↓reduceIte, pow_one]
    split <;> linarith
  · simp only [blend, fixed, cost, ↓reduceIte]
    have hi : 1 ≤ (2:ℝ)^P.count D := one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left (hp.suffix_bound (θ - w.1) D w.2)
      (sub_nonneg.mpr hb)]

theorem cost_mean (hp : Bounds P C η) (D : Draw J t) :
    (∑ a, P.flag D a * (P.cost D a : ℝ)) ≤ C + 1 := by
  rw [Fintype.sum_bool]
  simp only [flag,cost,Bool.false_eq_true,↓reduceIte,Nat.cast_one]
  linarith [hp.thin D, (hp.skip_range D).1]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (P : Model J W t) (b : Batches J I) (q : Design J I k t)

def prob (x : Control b k) : ℝ :=
  (∏ i, P.flag (b.draw q x.1 i) (x.2 i)) / Fintype.card (b.Seeds k)

def out (r : ℝ) (θ : F) (x : Control b k) (w : I → Full W) : ℝ :=
  ∏ i, blend r (P.fixed θ (b.draw q x.1 i) (x.2 i) (w i))

def total (x : Control b k) : ℕ := ∑ i, P.cost (b.draw q x.1 i) (x.2 i)

omit [Fintype W] in
theorem integrate (f : b.Seeds k → I → Bool → ℝ) :
    (∑ x : Control b k, P.prob b q x * ∏ i, f x.1 i (x.2 i)) =
    𝔼 u : b.Seeds k, ∏ i, ∑ a, P.flag (b.draw q u i) a * f u i a := by
  rw [Fintype.sum_prod_type, Fintype.expect_eq_sum_div_card]
  simp only [prob, div_mul_eq_mul_div, ← sum_div, ← prod_mul_distrib]
  simp_rw [Fintype.prod_sum]

omit [Fintype W] in
theorem prob_sum : ∑ x, P.prob b q x = 1 := by
  simpa only [prod_const_one, mul_one, flag_sum, Fintype.expect_const] using
    P.integrate b q (fun _ _ _ => 1)

omit [Fintype W] in
theorem out_mix (r : ℝ) (θ : F) (w : I → Full W) :
    (∑ x, P.prob b q x * P.out b q r θ x w) = b.joint (P.signal r θ) q w := by
  simpa only [out, Batches.joint, flag_mix] using
    P.integrate b q (fun u i a => blend r (P.fixed θ (b.draw q u i) a (w i)))

variable {P}

omit [DecidableEq I] in
theorem prob_nn (hp : Bounds P C η) (x : Control b k) : 0 ≤ P.prob b q x :=
  div_nonneg (prod_nonneg fun _ _ => flag_nn hp _ _) (by positivity)

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem out_nn (hp : Bounds P C η) (hr : r ∈ Set.Icc (0:ℝ) 1) (θ : F)
    (x : Control b k) (w : I → Full W) : 0 ≤ P.out b q r θ x w :=
  prod_nonneg fun _ _ => blend_nn hr (fixed_nn hp _ _ _ _)

omit [Fintype J] [DecidableEq J] in
theorem out_avg [Nonempty W] (hp : Bounds P C η) (r : ℝ) (θ : F) (x : Control b k) :
    (𝔼 w, P.out b q r θ x w) = 1 := by
  unfold out
  rw [avg_coords (fun i w => blend r (P.fixed θ (b.draw q x.1 i) (x.2 i) w))]
  simp only [blend_avg, fixed_avg hp, blend_one, prod_const_one]

theorem total_mean (hp : Bounds P C η) :
    (∑ x, P.prob b q x * (P.total b q x : ℝ)) ≤ Fintype.card I * (C + 1) := by
  simp only [total, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  have hi (i : I) (_ : i ∈ univ) :
      (∑ x, P.prob b q x * (P.cost (b.draw q x.1 i) (x.2 i) : ℝ)) ≤ C + 1 := by
    let f (u : b.Seeds k) (j : I) (a : Bool) :=
      if i = j then (P.cost (b.draw q u j) a : ℝ) else 1
    have hu (u : b.Seeds k) (j : I) :
        (∑ a, P.flag (b.draw q u j) a * f u j a) =
        if i = j then (∑ a, P.flag (b.draw q u j) a * (P.cost (b.draw q u j) a : ℝ))
        else 1 := by
      by_cases h : i = j <;> simp [h, f, flag]
    have he := P.integrate b q f
    simp_rw [hu, prod_ite_eq, mem_univ, ite_true] at he
    have h := he.trans_le (avg_bound fun u => cost_mean hp (b.draw q u i))
    simpa only [f, prod_ite_eq, mem_univ, ite_true] using h
  simpa only [card_univ, nsmul_eq_mul] using sum_le_card_nsmul univ _ _ hi

def limit (C : ℝ) (S : ℕ) := 10000 * (⌈C⌉₊ + 1) * S + 1

def tall (P : Model J W t) (b : Batches J I) (q : Design J I k t) (C : ℝ)
    (x : Control b k) : Prop :=
  limit C (Fintype.card I) < P.total b q x

theorem tall_small (hp : Bounds P C η) :
    (∑ x, if P.tall b q C x then P.prob b q x else 0) ≤ 1/10000 := by
  have hc : 0 < (limit C (Fintype.card I) : ℝ) := by unfold limit; positivity
  apply le_of_mul_le_mul_right _ hc
  rw [sum_mul]
  refine le_trans (b := ∑ x, P.prob b q x * (P.total b q x : ℝ)) (sum_le_sum ?_)
    ((total_mean b q hp).trans ?_)
  · intro x _
    split
    · next hx =>
      have h : (limit C (Fintype.card I) : ℝ) ≤ P.total b q x := by
        exact_mod_cast (show limit C (Fintype.card I) < P.total b q x from hx).le
      exact mul_le_mul_of_nonneg_left h (prob_nn b q hp x)
    · rw [zero_mul]
      exact mul_nonneg (prob_nn b q hp x) (by positivity)
  · unfold limit
    push_cast
    linarith [mul_le_mul_of_nonneg_left (Nat.le_ceil C) (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem out_bound (hp : Bounds P C η) (hr : r ∈ Set.Icc (0:ℝ) 1) (θ : F)
    (x : Control b k) (hx : ¬P.tall b q C x) (w : I → Full W) :
    P.out b q r θ x w ≤ 2 ^ limit C (Fintype.card I) := by
  refine le_trans (b := 2 ^ P.total b q x) ?_
    (pow_le_pow_right₀ (by norm_num) (le_of_not_gt hx))
  rw [total, ← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => blend_nn hr (fixed_nn hp _ _ _ _))
    (fun _ _ => fixed_bound hp hr _ _ _ _)

end Model
end Bridge

end

end Part

/- Disclosure.Privacy -/
section Part

/-!
# A fixed design for both secrets

Only the false inputs require a comparison of the affine samples with
independent ones. On a true input the estimate for the detector holds
for every draw of the local tickets.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

variable {I : Type} [Fintype I] [DecidableEq I] {d k : ℕ} {r C ε : ℝ} {P : Tree.Plan}

/-- Bounds on the batch sizes and the seed length for a given accuracy. -/
structure Valid (b : Batches (Tree.Node d) I) (C ε : ℝ) (k : ℕ) : Prop where
  size : ∀ j g, (univ.filter fun i => b.bucket j i = g).card ≤ 5120 ^ Tree.depth j
  seed : ∀ j, (b.groups j : ℝ) * (Real.exp C / Fintype.card (Seed k)) ≤ ε^2/2
  pos : 0 < ε
  small : ε ≤ 1
  total : (Fintype.card (Tree.Node d) : ℝ) * ε ≤ 1/10000

theorem signal_compare (hp : Tree.Bounds P C) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (b : Batches (Tree.Node d) I) (hb : Valid b C ε k) :
    (𝔼 p : Design (Tree.Node d) I k 26, 𝔼 w : I → Tree.Full d,
      |b.joint (signal P r 1) p w - ∏ i : I, 𝔼 z, signal P r 1 z (w i)|) ≤ 1/10000 := by
  let l (j : Tree.Node d) := C / 5120 ^ Tree.depth j
  have c := hp.one_le
  have hc : 0 ≤ C := by linarith
  refine le_trans (hybrid b Tree.depth (signal P r 1)
    (fun z w => blend_nn hr (hp.nonneg _ _ _)) (signal_mean hp _ _) l
    (fun _ => div_nonneg hc (by positivity)) ?_ ?_ hb.pos hb.small hb.seed) hb.total
  · intro E j hj hs
    exact (oneStep_blend hr (Tree.density P 1) (hp.nonneg _) E j hj).trans (hp.variance _ j E hj hs)
  intro j g
  have h : ((univ.filter fun i => b.bucket j i = g).card : ℝ) ≤
      (5120:ℝ) ^ Tree.depth j := by exact_mod_cast hb.size j g
  unfold l
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm C]
  exact mul_le_mul_of_nonneg_right h hc

def reference (P : Tree.Plan) (r : ℝ) (w : I → Tree.Full d) : ℝ :=
  ∏ i, 𝔼 z, signal P r 1 z (w i)

def approxError (P : Tree.Plan) (r : ℝ) (b : Batches (Tree.Node d) I)
    (p : Design (Tree.Node d) I k 26) : ℝ :=
  𝔼 w : I → Tree.Full d, |b.joint (signal P r 1) p w - reference P r w|

theorem reference_private (hp : Tree.Bounds P C)
    (ht : (Fintype.card I : ℝ) * (r^2 * C) ≤ (1/5000:ℝ)^2/2) :
    (𝔼 w : I → Tree.Full d, |reference P 0 w - reference P r w|) ≤ 1/5000 := by
  have hC := hp.one_le
  have hm : (𝔼 w : Tree.Full d, 𝔼 z, Tree.density P 1 z w) = 1 := by
    rw [expect_comm]
    simp only [hp.avg, Fintype.expect_const]
  have h := independent_private (fun w : Tree.Full d => 𝔼 z, Tree.density P 1 z w)
    hp.pos hm (hp.inverse d) (by linarith) ht
  simp only [reference, signal, blend_avg, blend_zero]
  simpa only [abs_sub_comm (∏ i : I, blend r _) _] using h

/-- One public choice suffices for all addresses and all database rows. -/
theorem private_design (hp : Tree.Bounds P C) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (b : Batches (Tree.Node d) I) (hb : Valid b C ε k)
    (ht : (Fintype.card I : ℝ) * (r^2 * C) ≤ (1/5000:ℝ)^2/2) :
    ∃ p : Design (Tree.Node d) I k 26,
      (𝔼 w : I → Tree.Full d, |b.joint (signal P 0 1) p w - b.joint (signal P r 1) p w|) ≤
        1/1000 := by
  have h : (𝔼 p : Design (Tree.Node d) I k 26, (approxError P 0 b p + approxError P r b p))
      ≤ 1/10000 + 1/10000 := by
    rw [expect_add_distrib]
    exact add_le_add (signal_compare hp (by constructor <;> norm_num) b hb)
      (signal_compare hp hr b hb)
  obtain ⟨p,_,h⟩ := exists_le_of_expect_le univ_nonempty h
  refine ⟨p,?_⟩
  have br (w : I → Tree.Full d) :
      |b.joint (signal P 0 1) p w - b.joint (signal P r 1) p w| ≤
      |b.joint (signal P 0 1) p w - reference P 0 w| +
      |b.joint (signal P r 1) p w - reference P r w| +
      |reference P 0 w - reference P r w| := by
    have h1 := abs_sub_le (b.joint (signal P 0 1) p w) (reference P 0 w)
      (b.joint (signal P r 1) p w)
    have h2 := abs_sub_le (reference P 0 w) (reference P r w) (b.joint (signal P r 1) p w)
    rw [abs_sub_comm (reference P r w)] at h2
    linarith
  have hp' := reference_private (d := d) hp ht
  have le := avg_le br
  simp only [expect_add_distrib] at le
  unfold approxError at h
  linarith

end Disclosure

end

end Part

/- Disclosure.Switch -/
section Part

/-!
# A choice between the prefix and the suffix

Given the ticket array, an extra bit per slot chooses the part of the tree
whose stops are enforced. The square root of the maximum density at a
fixed choice has bounded mean. This gives a short index for Alice even
though the largest possible density can be much greater.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

variable {d : ℕ} {P : Tree.Plan} {r C : ℝ}

def flagProb (P : Tree.Plan) (D : Tree.Draw d) (a : Bool) : ℝ :=
  if a then Tree.skipProb P D else 1 - Tree.skipProb P D

def fixed (P : Tree.Plan) (θ : F) (D : Tree.Draw d) (a : Bool) (w : Tree.Full d) : ℝ :=
  if a then Tree.suffix P (θ - w.1) D w.2 else Tree.stop w.1

def costRoot (P : Tree.Plan) (D : Tree.Draw d) (a : Bool) : ℝ :=
  if a then Real.sqrt (2^Tree.count P D) else 2

theorem flag_nn (hp : Tree.Bounds P C) (D : Tree.Draw d) (a : Bool) :
    0 ≤ flagProb P D a := by
  cases a
  · exact sub_nonneg.mpr (hp.skipProb_range D).2
  · exact (hp.skipProb_range D).1

theorem flag_sum (P : Tree.Plan) (D : Tree.Draw d) : ∑ a, flagProb P D a = 1 := by
  rw [Fintype.sum_bool]
  simp [flagProb]

theorem fixed_nn (hp : Tree.Bounds P C) (θ : F) (D : Tree.Draw d) (a : Bool)
    (w : Tree.Full d) : 0 ≤ fixed P θ D a w := by
  cases a
  · simp only [fixed, Tree.stop, Bool.false_eq_true, ↓reduceIte]; split <;> norm_num
  · exact hp.suffix_nonneg _ _ _

theorem fixed_avg (hp : Tree.Bounds P C) (θ : F) (D : Tree.Draw d) (a : Bool) :
    (𝔼 w, fixed P θ D a w) = 1 := by
  rw [avg_product]
  cases a
  · simp only [fixed, Bool.false_eq_true, ↓reduceIte, Fintype.expect_const]
    rw [Fintype.expect_eq_sum_div_card]
    simp [Tree.stop, Tree.Bit, ZMod.card]
  · simp only [fixed, ↓reduceIte, hp.suffix_avg, Fintype.expect_const]

theorem flag_mix (P : Tree.Plan) (θ : F) (D : Tree.Draw d) (w : Tree.Full d) (r : ℝ) :
    (∑ a, flagProb P D a * blend r (fixed P θ D a w)) = signal P r θ D w := by
  rw [Fintype.sum_bool]
  simp only [flagProb, fixed, signal, Tree.density, blend, Bool.false_eq_true, ↓reduceIte]
  ring

theorem root_nn (P : Tree.Plan) (D : Tree.Draw d) (a : Bool) :
    0 ≤ costRoot P D a := by unfold costRoot; split <;> positivity

theorem root_bound (hp : Tree.Bounds P C) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (θ : F) (D : Tree.Draw d) (a : Bool) (w : Tree.Full d) :
    blend r (fixed P θ D a w) ≤ costRoot P D a ^ 2 := by
  have ha := hr.1
  have hb := hr.2
  cases a
  · simp only [blend, fixed, Tree.stop, costRoot, Bool.false_eq_true, ↓reduceIte]
    split <;> linarith
  · simp only [blend, fixed, costRoot, ↓reduceIte, Real.sq_sqrt (by positivity : 0 ≤ (2:ℝ)^Tree.count P D)]
    have hi : 1 ≤ (2:ℝ)^Tree.count P D := one_le_pow₀ (by norm_num)
    rcases hp.suffix_mem (θ - w.1) D w.2 with h|h <;> rw [h] <;> nlinarith

theorem root_mean (hp : Tree.Bounds P C) (D : Tree.Draw d) :
    (∑ a, flagProb P D a * costRoot P D a) ≤ 3 := by
  have h : Tree.skipProb P D * Real.sqrt (2^Tree.count P D) ≤ 1 := by
    have H := hp.thin D
    rw [← Real.sq_sqrt (by positivity : 0 ≤ (2:ℝ)^Tree.count P D), ← mul_pow] at H
    nlinarith
  rw [Fintype.sum_bool]
  simp only [flagProb,costRoot,Bool.false_eq_true,↓reduceIte]
  linarith [(hp.skipProb_range D).1]

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

abbrev Control (b : Batches (Tree.Node d) I) (k : ℕ) := b.Seeds k × (I → Bool)

namespace Batches
variable (b : Batches (Tree.Node d) I) (P : Tree.Plan) (p : Design (Tree.Node d) I k 26)

def prob (x : Control b k) : ℝ :=
  (∏ i, flagProb P (b.draw p x.1 i) (x.2 i)) / Fintype.card (b.Seeds k)

def out (r : ℝ) (θ : F) (x : Control b k) (w : I → Tree.Full d) : ℝ :=
  ∏ i, blend r (fixed P θ (b.draw p x.1 i) (x.2 i) (w i))

def sizeRoot (x : Control b k) : ℝ :=
  ∏ i, costRoot P (b.draw p x.1 i) (x.2 i)

def tall (x : Control b k) : Prop :=
  10000 * 3^(Fintype.card I) < b.sizeRoot P p x

theorem integrate (f : b.Seeds k → I → Bool → ℝ) :
    (∑ x : Control b k, b.prob P p x * ∏ i, f x.1 i (x.2 i)) =
    𝔼 u : b.Seeds k, ∏ i, ∑ a, flagProb P (b.draw p u i) a * f u i a := by
  rw [Fintype.sum_prod_type, Fintype.expect_eq_sum_div_card]
  simp only [prob, div_mul_eq_mul_div, ← sum_div, ← prod_mul_distrib]
  simp_rw [Fintype.prod_sum]

theorem prob_sum : ∑ x, b.prob P p x = 1 := by
  simpa only [prod_const_one, mul_one, flag_sum, Fintype.expect_const] using
    b.integrate P p (fun _ _ _ => 1)

theorem out_mix (r : ℝ) (θ : F) (w : I → Tree.Full d) :
    (∑ x, b.prob P p x * b.out P p r θ x w) = b.joint (signal P r θ) p w := by
  simpa only [out, joint, flag_mix] using
    b.integrate P p (fun u i a => blend r (fixed P θ (b.draw p u i) a (w i)))

variable {P}

omit [DecidableEq I] in
theorem prob_nn (hp : Tree.Bounds P C) (x : Control b k) : 0 ≤ b.prob P p x :=
  div_nonneg (prod_nonneg fun _ _ => flag_nn hp _ _) (by positivity)

omit [DecidableEq I] in
theorem out_nn (hp : Tree.Bounds P C) (hr : r ∈ Set.Icc (0:ℝ) 1) (θ : F)
    (x : Control b k) (w : I → Tree.Full d) : 0 ≤ b.out P p r θ x w :=
  prod_nonneg fun _ _ => blend_nn hr (fixed_nn hp _ _ _ _)

theorem out_avg (hp : Tree.Bounds P C) (r : ℝ) (θ : F) (x : Control b k) :
    (𝔼 w, b.out P p r θ x w) = 1 := by
  unfold out
  rw [avg_coords (fun i w => blend r (fixed P θ (b.draw p x.1 i) (x.2 i) w))]
  simp only [blend_avg, fixed_avg hp, blend_one, prod_const_one]

theorem tall_small (hp : Tree.Bounds P C) :
    (∑ x, if b.tall P p x then b.prob P p x else 0) ≤ 1/10000 := by
  have H : (∑ x, b.prob P p x * b.sizeRoot P p x) ≤ 3 ^ Fintype.card I := by
    unfold sizeRoot
    rw [b.integrate P p (fun u i a => costRoot P (b.draw p u i) a)]
    apply avg_bound
    intro u
    rw [← card_univ (α := I), ← prod_const]
    exact prod_le_prod (fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (flag_nn hp _ _) (root_nn P _ _)) (fun _ _ => root_mean hp _)
  have hc : 0 < (10000:ℝ) * 3 ^ Fintype.card I := by positivity
  apply le_of_mul_le_mul_right _ hc
  rw [sum_mul]
  refine le_trans (b := ∑ x, b.prob P p x * b.sizeRoot P p x) (sum_le_sum ?_) (by linarith)
  intro x _
  split
  · next hx => exact mul_le_mul_of_nonneg_left (le_of_lt hx) (b.prob_nn p hp x)
  · rw [zero_mul]
    exact mul_nonneg (b.prob_nn p hp x) (prod_nonneg fun _ _ => root_nn _ _ _)

omit [DecidableEq I] in
theorem out_bound (hp : Tree.Bounds P C) (hr : r ∈ Set.Icc (0:ℝ) 1) (θ : F)
    (x : Control b k) (hx : ¬b.tall P p x) (w : I → Tree.Full d) :
    b.out P p r θ x w ≤ 2 ^ (28 + 4 * Fintype.card I) := by
  have h : b.out P p r θ x w ≤ (b.sizeRoot P p x)^2 := by
    unfold sizeRoot
    rw [← prod_pow]
    exact prod_le_prod (fun _ _ => blend_nn hr (fixed_nn hp _ _ _ _))
      (fun _ _ => root_bound hp hr _ _ _ _)
  refine h.trans ((pow_le_pow_left₀ (prod_nonneg fun _ _ => root_nn _ _ _) (le_of_not_gt hx) 2).trans ?_)
  rw [mul_pow, pow_add, pow_mul, ← pow_mul, mul_comm (Fintype.card I), pow_mul]
  exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (by positivity) (by positivity)

end Batches
end Disclosure

end

end Part

/- Exact.Encoding -/
section Part

/-!
# Encoding finite alphabets by bit strings

The intermediate protocols use convenient finite types. A bijection for
the tape and two injections for the messages turn them into protocols on
strings of the stated lengths. The decoder returns zero on invalid labels.
-/

noncomputable section
namespace CDS
open Compiler

variable {X Y R A B : Type} {n r a b : ℕ}

def Protocol.Bits (_p : Protocol X Y R A B) (r a b : ℕ) : Prop :=
  Finite R ∧ Finite A ∧ Finite B ∧
  Nat.card R = 2 ^ r ∧ Nat.card A ≤ 2 ^ a ∧ Nat.card B ≤ 2 ^ b

structure Encoding (R A B : Type) (r a b : ℕ) where
  tape : Input r ≃ R
  left : A ↪ Input a
  right : B ↪ Input b

theorem Protocol.Bits.encoding {p : Protocol X Y R A B} (h : p.Bits r a b) :
    Nonempty (Encoding R A B r a b) := by
  obtain ⟨hr, ha, hb, hR, hA, hB⟩ := h
  have : Fintype R := Fintype.ofFinite R
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card] at hR hA hB
  obtain ⟨e⟩ : Nonempty (Input r ≃ R) := Fintype.card_eq.mp (by simpa [Input] using hR.symm)
  obtain ⟨l⟩ : Nonempty (A ↪ Input a) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Input] using hA)
  obtain ⟨t⟩ : Nonempty (B ↪ Input b) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Input] using hB)
  exact ⟨⟨e, l, t⟩⟩

namespace Encoding
variable (e : Encoding R A B r a b) (p : Protocol X (Input n) R A B)

def encode : BitProtocol X n r a b where
  alice x s u := e.left (p.alice x s (e.tape u))
  bob y u := e.right (p.bob y (e.tape u))
  decode x y v w :=
    match Function.partialInv e.left v, Function.partialInv e.right w with
    | some a, some b => p.decode x y a b
    | _, _ => 0

theorem decode (x : X) (y : Input n) (s : ZMod 2) (u : Input r) :
    (e.encode p).decode x y ((e.encode p).alice x s u) ((e.encode p).bob y u) =
      p.decode x y (p.alice x s (e.tape u)) (p.bob y (e.tape u)) := by
  simp only [encode, Function.partialInv_left e.left.injective,
    Function.partialInv_left e.right.injective]

private theorem reindex {T O : Type} (t : T ≃ R) (g : R → O) (v : O) :
    mass (fun u => g (t u)) v = mass g v := by
  unfold mass
  rw [Nat.card_congr t, Nat.card_congr (t.subtypeEquiv (p := fun u => g (t u) = v)
    (q := fun w => g w = v) (fun _ => Iff.rfl))]

variable {p} {f : X → Input n → Bool}

theorem errors [Fintype A] [Fintype B] {ε : ℝ} (h : p.Errors f ε) :
    (e.encode p).Errors f ε := by
  constructor
  · intro x y he s
    simp only [decode]
    rw [reindex e.tape (fun t => decide (p.decode x y (p.alice x s t) (p.bob y t) ≠ s))]
    exact h.1 x y he s
  intro x y he
  refine le_trans (distance_map (e.left.prodMap e.right)
    (fun u => p.view x y 0 (e.tape u)) (fun u => p.view x y 1 (e.tape u))) ?_
  simpa only [distance, reindex] using h.2 x y he

theorem perfect (h : p.Perfect f) : (e.encode p).Perfect f := by
  constructor
  · intro x y he s u
    rw [decode]
    exact h.1 x y he s _
  intro x y he v
  let i := e.left.prodMap e.right
  by_cases hv : ∃ w, i w = v
  · obtain ⟨w, rfl⟩ := hv
    have hc (s : ZMod 2) :
        Nat.card {u // (e.encode p).view x y s u = i w} =
        Nat.card {t // p.view x y s t = w} :=
      Nat.card_congr (e.tape.subtypeEquiv (fun u => by
        change i (p.view x y s (e.tape u)) = i w ↔ _
        exact i.injective.eq_iff))
    rw [hc, hc, h.2 x y he w]
  have hc (s : ZMod 2) : Nat.card {u // (e.encode p).view x y s u = v} = 0 := by
    have : IsEmpty {u // (e.encode p).view x y s u = v} :=
      ⟨fun u => hv ⟨p.view x y s (e.tape u.val), u.property⟩⟩
    simp [Nat.card]
  rw [hc, hc]

end Encoding
end CDS

end

end Part

/- Exact.Conditional -/
section Part

/-!
# Conditioning on Bob's publication

We require privacy on each fiber of Bob's message. For correctness the
address used to define the fiber may differ from the address decoded.
Averaging over the fibers gives the ordinary error bounds.
-/

namespace CDS

variable {X Y R A B : Type}

namespace Compiler
open scoped Classical

/-- Fixing the second output gives the histogram of the first on the fiber. -/
theorem count_pair (u : R → A) (v : R → B) (a : A) (b : B) :
    count (fun r => (u r, v r)) (a, b) =
      count (fun r : {r // v r = b} => u r.val) a := by
  apply Nat.card_congr
  exact {
    toFun := fun r => ⟨⟨r.val, congrArg Prod.snd r.property⟩, congrArg Prod.fst r.property⟩
    invFun := fun t => ⟨t.val.val, Prod.ext t.property t.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

variable [Fintype R] [Nonempty R] [Fintype B]

/-- Add numerators and denominators before dividing, even for empty fibers. -/
private theorem fiber_bound (v : R → B) (w : B → ℕ) {ε : ℝ}
    (h : ∀ b, (w b : ℝ) / count v b ≤ ε)
    (hzero : ∀ b, IsEmpty {r // v r = b} → w b = 0) :
    ((∑ b, w b : ℕ) : ℝ) / Nat.card R ≤ ε := by
  apply (div_le_iff₀ (by exact_mod_cast (Nat.card_pos (α := R)) : (0 : ℝ) < Nat.card R)).mpr
  rw [← total_count v, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rcases isEmpty_or_nonempty {r // v r = b} with hb | hb
  · simp [hzero b hb, count]
  · have hc : 0 < count v b := Nat.card_pos
    exact (div_le_iff₀ (by exact_mod_cast hc : (0 : ℝ) < count v b)).mp (h b)

theorem mass_of_fibers (u : R → A) (v : R → B) (a : A) {ε : ℝ}
    (h : ∀ b, mass (fun r : {r // v r = b} => u r.val) a ≤ ε) :
    mass u a ≤ ε := by
  have heq : count u a = ∑ b, count (fun r : {r // v r = b} => u r.val) a := by
    simp_rw [count_sum]
    exact (Fintype.sum_fiberwise v (fun r => if u r = a then 1 else 0)).symm
  change (count u a : ℝ) / _ ≤ ε
  rw [heq]
  refine fiber_bound v _ h ?_
  intro b hb
  simp [count_sum]

theorem distance_of_fibers [Fintype A] (u u' : R → A) (v : R → B) {ε : ℝ}
    (h : ∀ b, distance (fun r : {r // v r = b} => u r.val)
      (fun r : {r // v r = b} => u' r.val) ≤ ε) :
    distance (fun r => (u r, v r)) (fun r => (u' r, v r)) ≤ ε := by
  have heq : excess (fun r => (u r, v r)) (fun r => (u' r, v r)) =
      ∑ b, excess (fun r : {r // v r = b} => u r.val)
        (fun r : {r // v r = b} => u' r.val) := by
    simp only [excess, Fintype.sum_prod_type, count_pair]
    exact Finset.sum_comm
  rw [distance_eq_excess, heq]
  refine fiber_bound v _ (fun b => ?_) ?_
  · simpa only [distance_eq_excess, count] using h b
  · intro b hb
    simp [excess, count_sum]

end Compiler

/-- The conditional hypotheses imply both transcript error bounds. -/
theorem Protocol.ConditionalErrors.errors [Fintype R] [Nonempty R] [Fintype A] [Fintype B]
    {p : Protocol X Y R A B} {f : X → Y → Bool} {ε : ℝ} (h : p.ConditionalErrors f ε) :
    p.Errors f ε := by
  constructor
  · intro x y hxy s
    exact Compiler.mass_of_fibers _ (p.bob y) true (fun b => h.1 x y b y hxy s)
  · intro x y hxy
    exact Compiler.distance_of_fibers (p.alice x 0) (p.alice x 1) (p.bob y)
      (fun b => h.2 x y b hxy)

end CDS

end Part

/- Exact.BaseDefs -/
section Part

/-!
# Data for the bounded-error protocol

A control selects a permutation of the public mask and a density on an
additive group of words. The locality equation lets Alice evaluate the
density without Bob's address. We use a short public list of words and
send just the index of the sampled entry.
-/

namespace CDS
open scoped BigOperators Classical

/-- Number of bits used to index the public list of words. -/
def baseWidth (u D k : ℕ) : ℕ := 2 * k + Nat.log 2 (u + D + 11) + 40

/-- Finite data for a protocol on an arbitrary row type. The control law
`p` uses counting measure and each density `E` uses uniform measure on `Z`. -/
structure BaseData {n : ℕ} {X : Type} (f : X → Input n → Bool)
    (K Z M : Type) [Fintype K] [Fintype Z] [AddCommGroup Z] [Fintype M]
    (b u D k : ℕ) where
  cardK : Fintype.card K ≤ 2 ^ u
  cardZ : Fintype.card Z ≤ 2 ^ D
  cardM : Fintype.card M = 2 ^ b
  p : K → ℝ
  p_nonneg : ∀ i, 0 ≤ p i
  p_sum : ∑ i, p i = 1
  publish : K → Input n → Equiv.Perm M
  shift : X → Input n → M → Z
  E : ZMod 2 → Bool → K → Z → ℝ
  E_nonneg : ∀ s θ i z, 0 ≤ E s θ i z
  E_mean : ∀ s θ i, (𝔼 z, E s θ i z) = 1
  h : Z → ZMod 2
  Tall : K → Prop
  tall_mass : (∑ i, if Tall i then p i else 0) ≤ 1 / 10000
  bounded : ∀ s θ i, ¬ Tall i → ∀ z, E s θ i z ≤ 2 ^ k
  locality : ∀ x s i r z y y',
    E s (f x y) i (z + shift x y (publish i y r)) =
      E s (f x y') i (z + shift x y' (publish i y' r))
  privacy : (𝔼 z, |∑ i, p i * (E 0 false i z - E 1 false i z)|) ≤ 1 / 1000
  correctness : ∀ s,
    (∑ i, p i * (𝔼 z, E s true i z * (if h z = s then 0 else 1))) ≤ 1 / 1000

end CDS

end Part

/- Disclosure.Experiment -/
section Part

/-!
# From the distribution estimates to the input of the sampling theorem

The remaining algebraic obligation is Access.agrees. It states that
the density of every fixed cut can be computed without knowing the
address. The total number of controls and words determines the size
of the list used for sampling.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

variable {I M : Type} [Fintype I] [DecidableEq I] {d k n : ℕ} {r C ε : ℝ} {P : Tree.Plan}

namespace Batches
variable (b : Batches (Tree.Node d) I) (p : Design (Tree.Node d) I k 26)

def controlBits (k : ℕ) : ℕ := (∑ j, b.groups j * k) + Fintype.card I

theorem control_card (k : ℕ) : Fintype.card (Control b k) = 2 ^ b.controlBits k := by
  unfold Control Seeds controlBits
  rw [Fintype.card_prod, Fintype.card_pi, pow_add, ← prod_pow_eq_pow_sum]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul,
    mul_comm k]

theorem expected_output (P : Tree.Plan) (r : ℝ) (θ : F) (e : (I → Tree.Full d) → ℝ) :
    (∑ x, b.prob P p x * (𝔼 w, b.out P p r θ x w * e w)) =
       𝔼 u : b.Seeds k, 𝔼 w, (∏ i, signal P r θ (b.draw p u i) (w i)) * e w := by
  simp_rw [mul_expect, ← mul_assoc]
  rw [← expect_sum_comm, expect_comm (univ : Finset (b.Seeds k))]
  apply avg_ext
  intro w
  rw [← sum_mul, ← expect_mul, b.out_mix]
  rfl

theorem check_correct (hp : Tree.Bounds P C) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hs : 1000 ≤ (Fintype.card I : ℝ) * r * ((5/1024 : ℝ)^d / C)) (s : F) :
    (∑ x, b.prob P p x * (𝔼 w, b.out P p (pulseRate r s) 0 x w *
      (if alarm w = s then 0 else 1))) ≤ 1/1000 := by
  rw [b.expected_output p P _ 0 (fun w => if alarm w = s then 0 else 1)]
  exact avg_bound fun _ => correct hp hr hs _ s

end Batches

/-- Each slot has a word of answers. The public mask is permuted as
a function of Bob's address and the control. At a fixed initial mask
Alice can evaluate the fixed density for any word and every row. -/
structure Access (P : Tree.Plan) (b : Batches (Tree.Node d) I)
    (p : Design (Tree.Node d) I k 26) (n : ℕ) (M : Type) where
  publish : Control b k → Bits n → Equiv.Perm M
  shift : (Bits n → F) → Bits n → M → I → Tree.Full d
  agrees : ∀ (g : Bits n → F) (x : Control b k) (m : M) (z : I → Tree.Full d)
      (i : I) (y y' : Bits n),
    fixed P (g y) (b.draw p x.1 i) (x.2 i) ((z + shift g y (publish x y m)) i) =
    fixed P (g y') (b.draw p x.1 i) (x.2 i) ((z + shift g y' (publish x y' m)) i)

/-- The path parity is zero at a true cell. -/
def theta (v : Bool) : F := if v then 0 else 1

def address (y : CDS.Input n) : Bits n := fun i => if y i then 1 else 0

def row {X : Type} (f : X → CDS.Input n → Bool) (x : X) (v : Bits n) : F :=
  theta (f x (fun i => decide (v i = 1)))

theorem row_address {X : Type} (f : X → CDS.Input n → Bool) (x : X) (y : CDS.Input n) :
    row f x (address y) = theta (f x y) := by
  unfold row
  congr 2
  funext i
  cases h : y i <;> simp [address, h]

theorem pulseRate_mem (hr : r ∈ Set.Icc (0:ℝ) 1) (s : F) :
    pulseRate r s ∈ Set.Icc (0:ℝ) 1 := by
  unfold pulseRate
  split
  · constructor <;> norm_num
  · exact hr

/-- The probability and the masks now give every field of the
list sampler. The same parameters work on all rows at once. -/
theorem experiment (hp : Tree.Bounds P C) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (b : Batches (Tree.Node d) I) (hb : Valid b C ε k)
    (ht : (Fintype.card I : ℝ) * (r^2 * C) ≤ (1/5000:ℝ)^2/2)
    (hs : 1000 ≤ (Fintype.card I : ℝ) * r * ((5/1024 : ℝ)^d / C))
    [Fintype M] {B D : ℕ} (hm : Fintype.card M = 2^B)
    (hw : Fintype.card (I → Tree.Full d) ≤ 2^D)
    (get : ∀ p : Design (Tree.Node d) I k 26, Access P b p n M)
    {X : Type} (f : X → CDS.Input n → Bool) :
    Nonempty (CDS.BaseData f (Control b k) (I → Tree.Full d) M B (b.controlBits k)
      D (28 + 4 * Fintype.card I)) := by
  obtain ⟨p,hp'⟩ := private_design hp hr b hb ht
  let a := get p
  refine ⟨{
    cardK := (b.control_card k).le
    cardM := hm
    cardZ := hw
    p := b.prob P p
    p_nonneg := b.prob_nn p hp
    p_sum := b.prob_sum P p
    publish := fun i y => a.publish i (address y)
    shift := fun x y => a.shift (row f x) (address y)
    E := fun s θ => b.out P p (pulseRate r s) (theta θ)
    E_nonneg := fun s _ => b.out_nn p hp (pulseRate_mem hr s) _
    E_mean := fun _ _ => b.out_avg p hp _ _
    h := alarm
    Tall := b.tall P p
    tall_mass := b.tall_small p hp
    bounded := fun s _ => b.out_bound p hp (pulseRate_mem hr s) _
    locality := ?_
    privacy := ?_
    correctness := b.check_correct p hp hr hs }⟩
  · intro x s i m z y y'
    unfold Batches.out
    apply prod_congr rfl
    intro j _
    have h := a.agrees (row f x) i m z j (address y) (address y')
    rw [row_address,row_address] at h
    exact congrArg (blend (pulseRate r s)) h
  · simp only [mul_sub, sum_sub_distrib, b.out_mix, pulseRate, theta,
      Bool.false_eq_true, one_ne_zero, ↓reduceIte]
    exact hp'

end Disclosure

end

end Part

/- Bridge.Experiment -/
section Part

/-!
# From a staged experiment to the list sampler

The only obligation left to the algebraic construction is Access.agrees.
It expresses locality for every fixed cut, before averaging any controls.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

variable {J W I M : Type} {t k n : ℕ} {P : Model J W t} {C η p r H ε : ℝ}
  {height : J → ℕ} {l : J → ℝ}

/-- The public mask is permuted as a function of Bob's address and the
control. At a fixed initial mask Alice can evaluate the fixed density
for any word and every row without knowing Bob's address. -/
structure Access [Add W] (P : Model J W t) (b : Batches J I) (q : Design J I k t)
    (n : ℕ) (M : Type) where
  publish : Control b k → Bits n → Equiv.Perm M
  shift : (Bits n → F) → Bits n → M → I → Full W
  agrees : ∀ (g : Bits n → F) (x : Control b k) (m : M) (z : I → Full W)
      (i : I) (y y' : Bits n),
    P.fixed (g y) (b.draw q x.1 i) (x.2 i) ((z + shift g y (publish x y m)) i) =
    P.fixed (g y') (b.draw q x.1 i) (x.2 i) ((z + shift g y' (publish x y' m)) i)

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (b : Batches J I) (q : Design J I k t)

def controlBits (k : ℕ) : ℕ := (∑ j, b.groups j * k) + Fintype.card I

theorem control_card (k : ℕ) : Fintype.card (Control b k) = 2 ^ controlBits b k := by
  unfold Control Batches.Seeds controlBits
  rw [Fintype.card_prod, Fintype.card_pi, pow_add, ← prod_pow_eq_pow_sum]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul,
    mul_comm k]

variable [Fintype W]

namespace Model

theorem expected_output (P : Model J W t) (r : ℝ) (θ : F) (e : (I → Full W) → ℝ) :
    (∑ x, P.prob b q x * (𝔼 w, P.out b q r θ x w * e w)) =
       𝔼 u : b.Seeds k, 𝔼 w, (∏ i, P.signal r θ (b.draw q u i) (w i)) * e w := by
  simp_rw [mul_expect, ← mul_assoc]
  rw [← expect_sum_comm, expect_comm (univ : Finset (b.Seeds k))]
  apply avg_ext
  intro w
  rw [← sum_mul, ← expect_mul, P.out_mix]
  rfl

theorem check_correct [Nonempty W] (hp : Bounds P C η) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hs : 1000 ≤ (Fintype.card I : ℝ) * r * η) (s : F) :
    (∑ x, P.prob b q x * (𝔼 w, P.out b q (pulseRate r s) 0 x w *
      (if P.alarm w = s then 0 else 1))) ≤ 1/1000 := by
  rw [P.expected_output b q _ 0 (fun w => if P.alarm w = s then 0 else 1)]
  exact avg_bound fun _ => correct hp hr hs _ s

end Model

theorem experiment [AddCommGroup W] (hp : Bounds P C η) (hv : Privacy P C p r height l)
    (hb : Valid b C p l k H ε)
    (ht : (Fintype.card I : ℝ) * (r^2 * (2*(C+1))) ≤ (1/5000:ℝ)^2/2)
    (hs : 1000 ≤ (Fintype.card I : ℝ) * r * η)
    [Fintype M] {B D : ℕ} (hm : Fintype.card M = 2^B)
    (hw : Fintype.card (I → Full W) ≤ 2^D)
    (get : ∀ q : Design J I k t, Access P b q n M)
    {X : Type} (f : X → CDS.Input n → Bool) :
    Nonempty (CDS.BaseData f (Control b k) (I → Full W) M B (controlBits b k)
      D (Model.limit C (Fintype.card I))) := by
  obtain ⟨q,hq⟩ := private_design hp hv b hb ht
  let a := get q
  have hr : r ∈ Set.Icc (0:ℝ) 1 := ⟨hv.rate.1.le, by linarith [hv.rate.2]⟩
  refine ⟨{
    cardK := (control_card b k).le
    cardM := hm
    cardZ := hw
    p := P.prob b q
    p_nonneg := Model.prob_nn b q hp
    p_sum := P.prob_sum b q
    publish := fun i y => a.publish i (address y)
    shift := fun x y => a.shift (row f x) (address y)
    E := fun s θ => P.out b q (pulseRate r s) (theta θ)
    E_nonneg := fun s _ => Model.out_nn b q hp (pulseRate_mem hr s) _
    E_mean := fun _ _ => Model.out_avg b q hp _ _
    h := P.alarm
    Tall := P.tall b q C
    tall_mass := Model.tall_small b q hp
    bounded := fun s _ => Model.out_bound b q hp (pulseRate_mem hr s) _
    locality := ?_
    privacy := ?_
    correctness := Model.check_correct b q hp hr hs }⟩
  · intro x s i m z y y'
    unfold Model.out
    apply prod_congr rfl
    intro j _
    have h := a.agrees (row f x) i m z j (address y) (address y')
    rw [row_address,row_address] at h
    exact congrArg (blend (pulseRate r s)) h
  · simp only [mul_sub, sum_sub_distrib, P.out_mix, pulseRate, theta,
      Bool.false_eq_true, one_ne_zero, ↓reduceIte]
    exact hq

end Bridge

end

end Part

/- Disclosure.Features -/
section Part

/-!
# Writing a decision as a sum of products

An arbitrary Boolean function of a ticket separates into one factor
depending on its affine map and one factor depending on the seed.
The number of terms is polynomial in the seed length for fixed ticket
length. This expansion works for all local decision rules.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

variable {k t : ℕ}

abbrev Term (k t : ℕ) := Bits t × (Fin t → Option (Fin k))

theorem card_term (k t : ℕ) : Fintype.card (Term k t) = 2^t * (k+1)^t := by
  simp [Term, Bits, F, ZMod.card]

def letter (p : Gen k t) (v : Bits t) (j : Fin t) : Option (Fin k) → F
  | none => 1 + v j + p.1 j
  | some i => p.2 i j

def selectBit (u : Seed k) : Option (Fin k) → F
  | none => 1
  | some i => if u i then 1 else 0

def feature (p : Gen k t) (h : Bits t → F) (a : Term k t) : F :=
  h a.1 * ∏ j, letter p a.1 j (a.2 j)

def coefficient (u : Seed k) (a : Term k t) : F :=
  ∏ j, selectBit u (a.2 j)

theorem equality_bit (x y : F) : 1 + x + y = if x = y then 1 else 0 := by
  revert x y
  decide

theorem letter_sum (p : Gen k t) (v : Bits t) (j : Fin t) (u : Seed k) :
    (∑ a, letter p v j a * selectBit u a) = if v j = ticket p u j then 1 else 0 := by
  rw [← equality_bit, Fintype.sum_option]
  simp only [ticket, letter, selectBit, Pi.add_apply, Finset.sum_apply, mul_one, add_assoc,
    mul_ite, mul_zero, ite_apply, Pi.zero_apply]

theorem feature_sum (p : Gen k t) (h : Bits t → F) (u : Seed k) :
    (∑ a, feature p h a * coefficient u a) = h (ticket p u) := by
  rw [Fintype.sum_prod_type]
  have at_v (v : Bits t) : (∑ a : Fin t → Option (Fin k),
      feature p h (v,a) * coefficient u (v,a)) = if v = ticket p u then h v else 0 := by
    simp only [feature, coefficient, mul_assoc, ← prod_mul_distrib, ← mul_sum]
    rw [← Fintype.prod_sum (fun j a => letter p v j a * selectBit u a)]
    simp_rw [letter_sum]
    by_cases hv : v = ticket p u
    · simp [hv]
    obtain ⟨j,hj⟩ : ∃ j, v j ≠ ticket p u j := by
      by_contra! h'
      exact hv (funext h')
    rw [prod_eq_zero (mem_univ j) (by simp [hj]), mul_zero, if_neg hv]
  simp_rw [at_v]
  simp

end Disclosure

end

end Part

/- Retrieval.Defs -/
section Part

/-! # The chain of binary queries

A block consists of a uniformly masked address and one auxiliary mask for each address
coordinate. Each answer reads the preceding blocks unchanged and its own block transformed
by the address. The block widths are allowed to grow geometrically along the chain.
-/

namespace Retrieval

abbrev Bits (n : ℕ) := Fin n → ZMod 2

abbrev Mask (n w : ℕ) := Bits n × (Fin n → Bits w)

abbrev Tape (n : ℕ) (w : ℕ → ℕ) := (i : ℕ) → Mask n (w i)

/-- The first coordinate is the masked address. Each bit of the masked address gates one
linear measurement of the first mask. -/
def visible {n w : ℕ} (C : Fin n → Bits n →ₗ[ZMod 2] Bits w) (y : Bits n)
    (ρ : Mask n w) : Mask n w :=
  (ρ.1 + y, fun i => ρ.2 i + (ρ.1 i + y i) • C i ρ.1)

/-- A chain of length m, including the terminal answer. The constant c controls the
width. Only blocks with indices strictly below m are needed. -/
structure Chain (n m c : ℕ) where
  w : ℕ → ℕ
  C : (j : ℕ) → Fin n → Bits n →ₗ[ZMod 2] Bits (w j)
  A : (Bits n → ZMod 2) → ℕ → Tape n w → ZMod 2
  width : ∀ j, w j ≤ c * 2 ^ j * (Nat.log 2 (n + 2)) ^ 4
  «prefix» : ∀ f j ρ ρ', (∀ i ≤ j, ρ i = ρ' i) → A f j ρ = A f j ρ'
  sum : ∀ f y ρ, (∑ j ∈ Finset.range m,
      A f j (Function.update ρ j (visible (C j) y (ρ j)))) = f y

end Retrieval

end Part

/- Disclosure.Blocks -/
section Part

/-!
# Packing masks for many slots

The first array carries one address mask per term of a separated decision.
The second carries products of two terms. After the publication permutation,
a slot reads its original block if its decision is zero. At a stop, its
visible query is independent of the address.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

open Retrieval (Mask visible)

variable {L : Type} [Fintype L] {n w : ℕ}

abbrev Pack (L : Type) (n w : ℕ) :=
  (L → Bits n) × (L → L → Fin n → Bits w)

theorem card_pack (L : Type) [Fintype L] [DecidableEq L] (n w : ℕ) :
    Fintype.card (Pack L n w) =
      2 ^ (n * (Fintype.card L + Fintype.card L ^ 2 * w)) := by
  simp only [Pack, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    F, ZMod.card, Bits, ← pow_mul, ← pow_add]
  congr 1
  ring

def readBlock (φ : L → F) (m : Pack L n w) : Mask n w :=
  (∑ l, φ l • m.1 l, fun i => ∑ l, ∑ l', (φ l * φ l') • m.2 l l' i)

def change (C : Fin n → Bits n →ₗ[F] Bits w) (y : Bits n) (v : L → F)
    (a : L → Bits n) : L → L → Fin n → Bits w :=
  fun l l' i => (v l * a l' i) • C i y

def sendBlock (C : Fin n → Bits n →ₗ[F] Bits w) (y : Bits n)
    (v : L → F) : Equiv.Perm (Pack L n w) where
  toFun m := (m.1 + (fun l => v l • y), m.2 + change C y v m.1)
  invFun m := (m.1 - (fun l => v l • y), m.2 - change C y v (m.1 - fun l => v l • y))
  left_inv m := by simp
  right_inv m := by simp

theorem read_second (φ v : L → F) (a : L → Bits n) (i : Fin n) (b : Bits w) :
    (∑ l, ∑ l', (φ l * φ l') • (v l * a l' i) • b) =
      ((∑ l, φ l * v l) * (∑ l, φ l • a l) i) • b := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum, sum_smul, smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro l' _
  congr 1
  ring

theorem read_send (C : Fin n → Bits n →ₗ[F] Bits w) (y : Bits n) (v φ : L → F)
    (m : Pack L n w) :
    readBlock φ (sendBlock C y v m) =
      ((readBlock φ m).1 + (∑ l, φ l * v l) • y,
       fun i => (readBlock φ m).2 i + ((∑ l, φ l * v l) * (readBlock φ m).1 i) • C i y) := by
  change readBlock φ (m.1 + (fun l => v l • y), m.2 + change C y v m.1) = _
  apply Prod.ext
  · simp only [readBlock, Pi.add_apply, smul_add, smul_smul, sum_add_distrib, sum_smul]
  · funext i
    simp only [readBlock, change, Pi.add_apply, smul_add, sum_add_distrib]
    rw [read_second]

theorem read_pass (C : Fin n → Bits n →ₗ[F] Bits w) (y : Bits n) (v φ : L → F)
    (m : Pack L n w) (h : ∑ l, φ l * v l = 0) :
    readBlock φ (sendBlock C y v m) = readBlock φ m := by
  rw [read_send, h]
  simp

theorem double_zero (x : Bits n) : x + x = 0 := by
  funext i
  exact zadd _

theorem read_stop (C : Fin n → Bits n →ₗ[F] Bits w) (y : Bits n) (v φ : L → F)
    (m : Pack L n w) (h : ∑ l, φ l * v l = 1) :
    visible C y (readBlock φ (sendBlock C y v m)) = visible C 0 (readBlock φ m) := by
  rw [read_send, h, one_smul]
  generalize readBlock φ m = a
  apply Prod.ext
  · simp only [visible, add_assoc, double_zero, add_zero]
  · funext i
    simp only [visible, Pi.add_apply, Pi.zero_apply, add_assoc, zadd, add_zero, one_mul,
      map_add, smul_add]
    rw [add_left_comm (_ • C i y), double_zero, add_zero]

end Disclosure

end

end Part

/- Disclosure.Tape -/
section Part

/-!
# Successive answers on one path

At a stop, the current visible block and all previous raw blocks agree
for every address. This is precisely the information used by a single
answer. A path that continues passes its raw blocks to the next segment.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

open Retrieval (Mask Tape Chain visible)
open Tree (Branch Node Draw Word)

variable {n m c j : ℕ} {w : ℕ → ℕ} {y y' : Bits n}

def Before (j : ℕ) (ρ ρ' : Tape n w) : Prop := ∀ i < j, ρ i = ρ' i

def ans (a : Chain n m c) (g : Bits n → F) (y : Bits n) (ρ : Tape n a.w) (j : ℕ) : F :=
  a.A g j (Function.update ρ j (visible (a.C j) y (ρ j)))

def rest (a : Chain n m c) (g : Bits n → F) (y : Bits n) (ρ : Tape n a.w) (j : ℕ) : F :=
  g y - ∑ i ∈ range j, ans a g y ρ i

def Safe (a : Chain n m c) (y y' : Bits n) (ρ ρ' : Tape n a.w) (j : ℕ) (stop : Prop) : Prop :=
  if stop then visible (a.C j) y (ρ j) = visible (a.C j) y' (ρ' j) else ρ j = ρ' j

variable {a : Chain n m c} {ρ ρ' : Tape n a.w}

theorem ans_eq (g : Bits n → F) (h : Before j ρ ρ')
    (hv : visible (a.C j) y (ρ j) = visible (a.C j) y' (ρ' j)) :
    ans a g y ρ j = ans a g y' ρ' j := by
  apply a.prefix
  intro i hi
  rcases hi.eq_or_lt with rfl|hi
  · simpa only [Function.update_self]
  rw [Function.update_of_ne hi.ne, Function.update_of_ne hi.ne, h i hi]

theorem rest_eq (g : Bits n → F) (y : Bits n) (h : Before j ρ ρ') :
    rest a g y ρ j = rest a g y ρ' j := by
  unfold rest
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  exact ans_eq g (fun t ht => h t (ht.trans hi')) (by rw [h _ hi'])

theorem rest_cons (g : Bits n → F) (y : Bits n) (ρ : Tape n a.w) (j l : ℕ) :
    rest a g y ρ (j+l) =
      rest a g y ρ j - ∑ i : Fin l, ans a g y ρ (j + i.val) := by
  simp only [rest, sum_range_add, sub_sub]
  rw [Fin.sum_univ_eq_sum_range (fun i => ans a g y ρ (j+i)) l]

theorem rest_last (h : m = j + 32) (g : Bits n → F) (y : Bits n) (ρ : Tape n a.w) :
    rest a g y ρ j =
      (∑ i : Fin 31, ans a g y ρ (j + i.val)) + ans a g y ρ (j + 31) := by
  subst m
  have hf : rest a g y ρ (j+32) = 0 := sub_eq_zero.mpr (a.sum g y ρ).symm
  rw [rest_cons, Fin.sum_univ_castSucc] at hf
  exact sub_eq_zero.mp hf

abbrev Strip (n : ℕ) (w : ℕ → ℕ) := Fin 32 → Tape n w

def extend (j : ℕ) (ρ : Tape n w) (r : Strip n w) : Tape n w :=
  fun i => if i < j then ρ i else r ⟨(i - j) % 32, Nat.mod_lt _ (by decide)⟩ i

theorem extend_before (j : ℕ) (ρ : Tape n w) (r : Strip n w) :
    Before j (extend j ρ r) ρ := by
  intro i hi
  simp [extend, hi]

theorem extend_at (j : ℕ) (ρ : Tape n w) (r : Strip n w) (i : Fin 32) :
    extend j ρ r (j + i.val) = r i (j + i.val) := by
  simp [extend, Nat.mod_eq_of_lt i.isLt]

def StripSafe (a : Chain n m c) (y y' : Bits n) (j : ℕ) (r r' : Strip n a.w)
    (s : Option (Fin 32)) : Prop :=
  ∀ i, Safe a y y' (r i) (r' i) (j + i.val) (s = some i)

variable {r r' : Strip n a.w} {s : Option (Fin 32)}

theorem before_strip (h : Before j ρ ρ') (hs : StripSafe a y y' j r r' s) {l : ℕ}
    (hl : l ≤ 32) (hp : ∀ i : Fin 32, i.val < l → s ≠ some i) :
    Before (j+l) (extend j ρ r) (extend j ρ' r') := by
  intro i hi
  by_cases hlt : i < j
  · rw [extend_before j ρ r i hlt, extend_before j ρ' r' i hlt, h i hlt]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hlt)
  have hu : u < l := by omega
  let t : Fin 32 := ⟨u, hu.trans_le hl⟩
  have he := hs t
  rw [Safe, if_neg (hp t hu)] at he
  rw [extend_at j ρ r t, extend_at j ρ' r' t]
  exact he

theorem stop_strip (g : Bits n → F) (h : Before j ρ ρ') {i : Fin 32}
    (hs : StripSafe a y y' j r r' (some i)) :
    ans a g y (extend j ρ r) (j + i.val) = ans a g y' (extend j ρ' r') (j + i.val) := by
  apply ans_eq g (before_strip h hs i.isLt.le (by
    intro l hl
    exact fun h => (show l ≠ i from Fin.ne_of_lt hl) (Option.some.inj h).symm))
  rw [extend_at, extend_at]
  simpa only [Safe, ite_true] using hs i

end Disclosure

end

end Part

/- Bridge.Path -/
section Part

/-!
# Reading a chain on each path

The first block is shared by every path. Each subsequent role takes
its own mask from the corresponding edge. At the first marked edge
the reader only needs the visible block and the earlier raw blocks.
-/

noncomputable section
namespace Bridge.Layout
open Disclosure Finset
open scoped Classical BigOperators
open Retrieval (Tape Chain visible)

variable {J W : Type} {t m B n c : ℕ} {w : ℕ → ℕ} (L : Layout J W t m B)

/-- Place the edge masks on one tape in path order. Only the block at
the stage of an edge is ever used from that edge's tape. -/
def route (ρ : Tape n w) (r : J × Fin B → Tape n w) (a : L.Path) : Tape n w
  | 0 => ρ 0
  | i + 1 => if h : i < m then r (L.edge a ⟨i,h⟩) (i+1) else ρ (i+1)

theorem route_zero (ρ : Tape n w) (r : J × Fin B → Tape n w) (a : L.Path) :
    L.route ρ r a 0 = ρ 0 := rfl

theorem route_edge (ρ : Tape n w) (r : J × Fin B → Tape n w) (a : L.Path) (i : Fin m) :
    L.route ρ r a (i.val+1) = r (L.edge a i) (i.val+1) := by
  simp [route, i.isLt]

variable (A : Chain n (m+1) c) (g : Bits n → F) (y : Bits n)
  (ρ : Tape n A.w) (r : J × Fin B → Tape n A.w)

def answers (a : L.Path) (i : Fin m) := ans A g y (L.route ρ r a) (i.val + 1)

def shift : Full W := (ans A g y ρ 0, L.make (L.answers A g y ρ r))

theorem consistent : L.Consistent (L.answers A g y ρ r) := by
  intro a b i he
  apply ans_eq
  · intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      let u : Fin m := ⟨j, by omega⟩
      rw [L.route_edge ρ r a u, L.route_edge ρ r b u, he u (by change j ≤ i.val; omega)]
  · rw [L.route_edge, L.route_edge, he i le_rfl]

theorem parity (a : L.Path) : ∑ i, L.answers A g y ρ r a i = g y - ans A g y ρ 0 := by
  have he : ans A g y (L.route ρ r a) 0 = ans A g y ρ 0 :=
    ans_eq g (by intro i hi; omega) rfl
  have h : (∑ j ∈ range (m+1), ans A g y (L.route ρ r a) j) = g y :=
    A.sum g y (L.route ρ r a)
  rw [sum_range_succ', he] at h
  unfold answers
  rw [Fin.sum_univ_eq_sum_range (fun i => ans A g y (L.route ρ r a) (i+1)) m]
  exact eq_sub_of_add_eq h

variable {L A y ρ r} {y' : Bits n} {ρ' : Tape n A.w} {r' : J × Fin B → Tape n A.w}
  {D : Draw J t}

def Good (L : Layout J W t m B) (A : Chain n (m+1) c) (D : Draw J t)
    (y y' : Bits n) (r r' : J × Fin B → Tape n A.w) : Prop :=
  ∀ e : J × Fin B, Safe A y y' (r e) (r' e) (L.stage e.1 e.2)
    (L.mark e.1 e.2 (D e.1))

theorem Good.edge_safe (h : L.Good A D y y' r r') (a : L.Path) (i : Fin m) :
    Safe A y y' (r (L.edge a i)) (r' (L.edge a i)) (i.val+1) (L.marked D a i) := by
  have he := h (L.edge a i)
  rw [L.aligned] at he
  exact he

theorem first_equal (h0 : ρ 0 = ρ' 0) (h : L.Good A D y y' r r')
    (a : L.Path) (i : Fin m) (hi : L.marked D a i)
    (he : ∀ j < i, ¬ L.marked D a j) :
    L.answers A g y ρ r a i = L.answers A g y' ρ' r' a i := by
  apply ans_eq
  · intro j hj
    cases j with
    | zero => exact h0
    | succ j =>
      let u : Fin m := ⟨j, by omega⟩
      rw [L.route_edge ρ r a u, L.route_edge ρ' r' a u]
      simpa only [Safe, if_neg (he u (by change j < i.val; omega))] using h.edge_safe a u
  · rw [L.route_edge, L.route_edge]
    simpa only [Safe, if_pos hi] using h.edge_safe a i

theorem whole_equal [AddCommGroup W] {P : Model J W t} (hl : L.Local P) (flag : Bool)
    (h0 : Safe A y y' ρ ρ' 0 (flag = false)) (h : L.Good A D y y' r r') (z : Full W) :
    P.fixed (g y) D flag (z + L.shift A g y ρ r) =
    P.fixed (g y') D flag (z + L.shift A g y' ρ' r') := by
  cases flag
  · have hh : ans A g y ρ 0 = ans A g y' ρ' 0 :=
      ans_eq g (by intro i hi; omega) (by simpa only [Safe, ite_true] using h0)
    simp only [Model.fixed, Bool.false_eq_true, ↓reduceIte, Prod.fst_add, shift, hh]
  · have hh : ρ 0 = ρ' 0 := by simpa only [Safe, Bool.true_eq_false, ↓reduceIte] using h0
    simp only [Model.fixed, ↓reduceIte, Prod.fst_add, Prod.snd_add, shift]
    rw [add_comm z.1, ← sub_sub, add_comm z.1, ← sub_sub]
    exact hl D _ _ _ _ (L.consistent A g y ρ r) (L.consistent A g y' ρ' r')
      (L.parity A g y ρ r) (L.parity A g y' ρ' r') (first_equal g hh h) z.1 z.2

end Bridge.Layout

end

end Part

/- Disclosure.Paths -/
section Part

/-!
# Linking the path parities to local stops

The sum of all answers on every path is the value of Alice's row at
the chosen address. Only the free answers are used to shift the word.
At a leaf the parity supplies the missing answer. Independence at first
stops therefore suffices for the entire fixed density.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

open Retrieval (Tape Chain)
open Tree (Branch Node Draw Word Plan Ticket)

variable {n m c j d : ℕ} {w : ℕ → ℕ} {y y' : Bits n}

abbrev Source (d n : ℕ) (w : ℕ → ℕ) := Node d → Branch → Strip n w

def down (R : Source (d+1) n w) (s : Branch) : Source d n w :=
  fun u => R (some (s, u))

def mark (P : Plan) (d t : ℕ) (v : Ticket) (s : Branch) : Option (Fin 32) :=
  if t = d then some (P.leaf v) else (P.branch v s).map (Fin.castLE (by decide))

def Good (P : Plan) (a : Chain n m c) (y y' : Bits n) (j : ℕ) (D : Draw d)
    (R R' : Source d n a.w) : Prop :=
  ∀ u s, StripSafe a y y' (j + 10 * Tree.depth u) (R u s) (R' u s)
    (mark P d (Tree.depth u) (D u) s)

variable {a : Chain n m c} {ρ ρ' : Tape n a.w} {P : Plan}

theorem Good.below {D : Draw (d+1)} {R R' : Source (d+1) n a.w}
    (h : Good P a y y' j D R R') (s : Branch) :
    Good P a y y' (j+10) (Tree.child D s) (down R s) (down R' s) := by
  intro u t
  have hh := h (some (s,u)) t
  have hidx : j + 10 * (Tree.depth u + 1) = j + 10 + 10 * Tree.depth u := by omega
  simpa only [mark, Tree.depth, hidx, Nat.succ.injEq, Tree.child, down] using hh

theorem Good.top {D : Draw (d+1)} {R R' : Source (d+1) n a.w}
    (h : Good P a y y' j D R R') (s : Branch) :
    StripSafe a y y' j (R none s) (R' none s)
      ((P.branch (D none) s).map (Fin.castLE (by decide))) := by
  simpa [mark, Tree.depth] using h none s

noncomputable def compute (a : Chain n m c) (g : Bits n → F) (y : Bits n) :
    {d : ℕ} → ℕ → Tape n a.w → Source d n a.w → Word d
  | 0, j, ρ, R => fun i => ans a g y (extend j ρ (R () 0)) (j+i.val)
  | d+1, j, ρ, R => fun s =>
    let σ := extend j ρ (R none s)
    (fun i => ans a g y σ (j+i.val), compute a g y (d := d) (j+10) σ (down R s))

theorem leaf_answer (h : m = j + 32) (g : Bits n → F) (y : Bits n)
    (jρ : Tape n a.w) (r : Strip n a.w) (z : Tree.Leaf) (b : F) (i : Fin 32) :
    Tree.leafBit (rest a g y jρ j - b)
        (z + fun t => ans a g y (extend j jρ r) (j + t.val)) i =
      Tree.leafBit (-b) z i + ans a g y (extend j jρ r) (j + i.val) := by
  refine Fin.lastCases ?_ (fun t => ?_) i
  · rw [← rest_eq g y (extend_before j jρ r), rest_last h]
    simp only [Tree.leafBit, Fin.lastCases_last, Pi.add_apply, sum_add_distrib, Fin.val_last]
    abel
  · simp [Tree.leafBit]

theorem cut_equal (g : Bits n → F) {D : Draw d} {R R' : Source d n a.w}
    (hm : m = j + 10*d + 32) (h : Before j ρ ρ') (hs : Good P a y y' j D R R')
    (b : F) (z : Word d) :
    Tree.suffix P (rest a g y ρ j - b) D (z + compute a g y j ρ R) =
    Tree.suffix P (rest a g y' ρ' j - b) D (z + compute a g y' j ρ' R') := by
  induction d generalizing j ρ ρ' b with
  | zero =>
    have hv : StripSafe a y y' j (R () 0) (R' () 0) (some (P.leaf (D ()))) := by
      simpa [Tree.depth, mark] using hs () 0
    simp only [Nat.mul_zero, Nat.add_zero] at hm
    rw [Tree.suffix, Tree.suffix, compute, compute]
    apply congrArg Tree.stop
    exact (leaf_answer (a:=a) hm g y ρ (R () 0) z b _).trans
      ((congrArg (_ + ·) (stop_strip g h hv)).trans
       (leaf_answer (a:=a) hm g y' ρ' (R' () 0) z b _).symm)
  | succ d ih =>
    rw [Tree.suffix, Tree.suffix]
    apply prod_congr rfl
    intro s _
    have ht := hs.top s
    cases hq : P.branch (D none) s with
    | some i =>
      rw [hq, Option.map_some] at ht
      change Tree.stop ((z s).1 i + ans a g y (extend j ρ (R none s)) (j+i.val)) =
        Tree.stop ((z s).1 i + ans a g y' (extend j ρ' (R' none s)) (j+i.val))
      exact congrArg (fun x => Tree.stop ((z s).1 i + x)) (stop_strip g h ht)
    | none =>
      rw [hq, Option.map_none] at ht
      have he := before_strip h ht (l := 10) (by decide) (by simp)
      have hh := ih (j := j+10) (by omega) he (hs.below s)
        (b + ∑ i, (z s).1 i) (z s).2
      have step (t : Bits n) (σ : Tape n a.w) (r : Strip n a.w) :
          rest a g t (extend j σ r) (j+10) - (b + ∑ i, (z s).1 i) =
            rest a g t σ j - b -
              ∑ i : Fin 10, ((z s).1 i + ans a g t (extend j σ r) (j+i.val)) := by
        rw [rest_cons, rest_eq g t (extend_before j σ r), sum_add_distrib]
        abel
      rw [step, step] at hh
      exact hh

def fullShift (a : Chain n m c) (g : Bits n → F) (y : Bits n) (ρ : Tape n a.w)
    (R : Source d n a.w) : Tree.Full d :=
  (ans a g y ρ 0, compute a g y 1 ρ R)

theorem whole_equal (g : Bits n → F) {D : Draw d} {R R' : Source d n a.w}
    (hm : m = 33 + 10*d) (e : Bool) (hp : Safe a y y' ρ ρ' 0 (e = false))
    (hs : Good P a y y' 1 D R R') (z : Tree.Full d) :
    fixed P (g y) D e (z + fullShift a g y ρ R) =
      fixed P (g y') D e (z + fullShift a g y' ρ' R') := by
  cases e
  · have hh := ans_eq g (ρ := ρ) (ρ' := ρ') (j:=0) (a:=a) (y:=y) (y':=y')
      (by intro i hi; omega) (by simpa [Safe] using hp)
    simp only [fixed, fullShift, Prod.fst_add, Bool.false_eq_true, ↓reduceIte, hh]
  · have hh : Before 1 ρ ρ' := by
      intro i hi
      have : i = 0 := by omega
      subst i
      simpa [Safe] using hp
    have hc := cut_equal g (by omega) hh hs z.1 z.2
    have step (t : Bits n) (σ : Tape n a.w) :
        rest a g t σ 1 - z.1 = g t - (z.1 + ans a g t σ 0) := by
      simp only [rest, sum_range_one]
      abel
    rw [step, step] at hc
    exact hc

end Disclosure

end

end Part

/- Disclosure.Masks -/
section Part

/-!
# Bob's entire message

At a given location, branch and role in the chain, only one packed block
per batch is needed. A slot recovers a block by taking linear combinations
with coefficients determined by the public design. The common prefix uses
a separate block in each slot.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

open Retrieval (Tape Chain Mask)
open Tree (Node Branch Plan)

variable {n m c k d : ℕ} {I L : Type}

def onTape (a : Chain n m c) (j : ℕ) (q : Mask n (a.w j)) : Tape n a.w :=
  Function.update 0 j q

theorem packed_safe [Fintype L] (a : Chain n m c) (j : ℕ) (q : Pack L n (a.w j))
    (y y' : Bits n) (φ v : L → F) (s : Prop)
    (he : ∑ l, φ l * v l = if s then 1 else 0) :
    Safe a y y' (onTape a j (readBlock φ (sendBlock (a.C j) y v q)))
      (onTape a j (readBlock φ (sendBlock (a.C j) y' v q))) j s := by
  simp only [Safe, onTape, Function.update_self]
  by_cases hs : s
  · rw [if_pos hs] at he ⊢
    rw [read_stop _ _ _ _ _ he, read_stop _ _ _ _ _ he]
  · rw [if_neg hs] at he ⊢
    rw [read_pass _ _ _ _ _ he, read_pass _ _ _ _ _ he]

def stage (u : Node d) (i : Fin 32) : ℕ := 1 + 10 * Tree.depth u + i.val

abbrev Message (a : Chain n m c) (b : Batches (Node d) I) (k : ℕ) :=
  (I → Pack Unit n (a.w 0)) ×
    ((u : Node d) → Branch → (i : Fin 32) → Fin (b.groups u) →
      Pack (Term k 26) n (a.w (stage u i)))

variable (a : Chain n m c) (b : Batches (Node d) I)

def publish (x : Control b k) (y : Bits n) : Equiv.Perm (Message a b k) :=
  Equiv.prodCongr
    (Equiv.piCongrRight (fun i =>
      sendBlock (a.C 0) y (fun _ : Unit => if x.2 i = false then 1 else 0)))
    (Equiv.piCongrRight (fun u => Equiv.piCongrRight (fun _ : Branch =>
      Equiv.piCongrRight (fun i => Equiv.piCongrRight (fun t =>
        sendBlock (a.C (stage u i)) y (coefficient (x.1 u t)))))))

def front (q : Message a b k) (i : I) : Tape n a.w :=
  onTape a 0 (readBlock (fun _ => 1) (q.1 i))

def parts (P : Plan) (p : Design (Node d) I k 26) (q : Message a b k) (i : I) :
    Source d n a.w :=
  fun u s j => onTape a (stage u j)
    (readBlock (feature (p u i) (fun v =>
      if mark P d (Tree.depth u) v s = some j then 1 else 0))
      (q.2 u s j (b.bucket u i)))

theorem front_safe (x : Control b k) (y y' : Bits n) (q : Message a b k) (i : I) :
    Safe a y y' (front a b (publish a b x y q) i) (front a b (publish a b x y' q) i)
      0 (x.2 i = false) :=
  packed_safe a 0 (q.1 i) y y' (fun _ => 1)
    (fun _ => if x.2 i = false then 1 else 0) _ (by simp)

theorem parts_good (P : Plan) (p : Design (Node d) I k 26) (x : Control b k)
    (y y' : Bits n) (q : Message a b k) (i : I) :
    Good P a y y' 1 (b.draw p x.1 i)
      (parts a b P p (publish a b x y q) i) (parts a b P p (publish a b x y' q) i) := by
  intro u s j
  let h (v : Tree.Ticket) : F := if mark P d (Tree.depth u) v s = some j then 1 else 0
  exact packed_safe a (stage u j) (q.2 u s j (b.bucket u i)) y y'
    (feature (p u i) h) (coefficient (x.1 u (b.bucket u i))) _
    (by rw [feature_sum]; unfold h Batches.draw; split <;> simp_all)

def access (hm : m = 33 + 10*d) (P : Plan) (p : Design (Node d) I k 26) :
    Access P b p n (Message a b k) where
  publish := publish a b
  shift g y q i := fullShift a g y (front a b q i) (parts a b P p q i)
  agrees g x q z i y y' := whole_equal g hm (x.2 i) (front_safe a b x y y' q i)
    (parts_good a b P p x y y' q i) (z i)

end Disclosure

end

end Part

/- Bridge.Masks -/
section Part

/-!
# Address masking and the complete readout

Each slot uses a separate prefix mask. At a suffix port all slots in
one batch share a packed mask. The public design determines which linear
combination of its coordinates implements the local stop test.
-/

noncomputable section
namespace Bridge.Layout
open Disclosure Finset
open scoped Classical BigOperators
open Retrieval (Tape Chain)

variable {J W I : Type} {t m B n c k : ℕ} (L : Layout J W t m B)
  (A : Chain n (m+1) c) (b : Batches J I)

abbrev Message (k : ℕ) :=
  (I → Pack Unit n (A.w 0)) ×
    ((u : J) → (i : Fin B) → Fin (b.groups u) → Pack (Term k t) n (A.w (L.stage u i)))

def publish (x : Bridge.Control b k) (y : Bits n) : Equiv.Perm (L.Message A b k) :=
  Equiv.prodCongr
    (Equiv.piCongrRight (fun i =>
      sendBlock (A.C 0) y (fun _ : Unit => if x.2 i = false then 1 else 0)))
    (Equiv.piCongrRight (fun u =>
      Equiv.piCongrRight (fun i => Equiv.piCongrRight (fun a =>
        sendBlock (A.C (L.stage u i)) y (coefficient (x.1 u a))))))

def front (v : L.Message A b k) (i : I) : Tape n A.w :=
  onTape A 0 (readBlock (fun _ => 1) (v.1 i))

def parts (q : Design J I k t) (v : L.Message A b k) (i : I) :
    J × Fin B → Tape n A.w :=
  fun e => onTape A (L.stage e.1 e.2)
    (readBlock (feature (q e.1 i) (fun d => if L.mark e.1 e.2 d then 1 else 0))
      (v.2 e.1 e.2 (b.bucket e.1 i)))

theorem front_safe (x : Bridge.Control b k) (y y' : Bits n) (v : L.Message A b k) (i : I) :
    Safe A y y' (L.front A b (L.publish A b x y v) i) (L.front A b (L.publish A b x y' v) i)
      0 (x.2 i = false) :=
  packed_safe A 0 (v.1 i) y y' (fun _ => 1)
    (fun _ => if x.2 i = false then 1 else 0) _ (by simp)

theorem parts_good (q : Design J I k t) (x : Bridge.Control b k)
    (y y' : Bits n) (v : L.Message A b k) (i : I) :
    L.Good A (b.draw q x.1 i) y y'
      (L.parts A b q (L.publish A b x y v) i) (L.parts A b q (L.publish A b x y' v) i) := by
  intro e
  let h (d : Bits t) : F := if L.mark e.1 e.2 d then 1 else 0
  exact packed_safe A (L.stage e.1 e.2) (v.2 e.1 e.2 (b.bucket e.1 i)) y y'
    (feature (q e.1 i) h) (coefficient (x.1 e.1 (b.bucket e.1 i))) _
    (by rw [feature_sum]; rfl)

def access [AddCommGroup W] {P : Model J W t} (hl : L.Local P) (q : Design J I k t) :
    Bridge.Access P b q n (L.Message A b k) where
  publish := L.publish A b
  shift g y v i := L.shift A g y (L.front A b v i) (L.parts A b q v i)
  agrees g x v z i y y' := whole_equal g hl (x.2 i) (L.front_safe A b x y y' v i)
    (L.parts_good A b q x y y' v i) (z i)

end Bridge.Layout

end

end Part

/- Disclosure.Size -/
section Part

/-!
# Cardinalities and resource bounds

A batch at depth t requires masks whose widths grow as 1024^t.
We keep this weight in the sum until the batch count has been used.
The much larger space of free words enters Alice's width only through
a logarithm of its bit length.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

open Retrieval (Chain)
open Tree (Node Branch)

variable {n m c d k : ℕ} {I : Type} [Fintype I]

def terms (k : ℕ) := 2^26 * (k+1)^26

def blockWidth (n V w : ℕ) := n * (V + V^2 * w)

def messageBits (a : Chain n m c) (b : Batches (Node d) I) (k : ℕ) :=
  blockWidth n 1 (a.w 0) * Fintype.card I +
    ∑ u, (∑ i, blockWidth n (terms k) (a.w (stage u i)) * b.groups u) * 5

set_option synthInstance.maxSize 8192 in
instance messageFintype (a : Chain n m c) (b : Batches (Node d) I) (k : ℕ) :
    Fintype (Message a b k) := by
  unfold Message
  infer_instance

set_option synthInstance.maxSize 8192 in
theorem message_card (a : Chain n m c) (b : Batches (Node d) I) (k : ℕ) :
    Fintype.card (Message a b k) = 2 ^ messageBits a b k := by
  unfold Message messageBits blockWidth terms
  rw [Fintype.card_prod, Fintype.card_fun, card_pack, Fintype.card_unit, Fintype.card_pi,
    ← pow_mul, pow_add, ← prod_pow_eq_pow_sum]
  refine congrArg (Nat.mul _) ?_
  apply prod_congr rfl
  intro u _
  rw [Fintype.card_fun, Fintype.card_pi, pow_mul _ _ 5, ← prod_pow_eq_pow_sum]
  simp only [Branch, Fintype.card_fin, Fintype.card_fun, card_pack, card_term, ← pow_mul]

theorem word_card (d : ℕ) : Fintype.card (Tree.Word d) ≤ 2 ^ (50 * 5^d - 13) := by
  induction d with
  | zero =>
    change Fintype.card Tree.Leaf ≤ _
    rw [card_bits]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  | succ d ih =>
    change Fintype.card (Branch → Tree.Segment × Tree.Word d) ≤ _
    rw [Fintype.card_fun, Fintype.card_prod, show Fintype.card Tree.Segment = _ from card_bits 10]
    refine le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ih) _) ?_
    rw [← pow_add, ← pow_mul, pow_succ 5]
    apply Nat.pow_le_pow_right (by decide)
    have : Fintype.card Branch = 5 := Fintype.card_fin _
    rw [this]
    have hp : 0 < 5 ^ d := by positivity
    omega

theorem words_card (S d : ℕ) :
    Fintype.card (Fin S → Tree.Full d) ≤ 2 ^ (64 * 5^d * S) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
    show Fintype.card Tree.Bit = _ from ZMod.card 2]
  refine le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (word_card d)) _) ?_
  rw [← pow_succ', ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by have : 0 < 5^d := by positivity
                                                                     omega))

end Disclosure

end

end Part

/- Disclosure.Budget -/
section Part

/-!
# A bound for the cost of the masks and the controls

A constant number of roles per location and a polynomial in the seed
length suffice to encode the blocks for a batch. We charge every batch
for the largest possible stage in its location.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

open Retrieval (Chain)
open Tree (Node)

variable {n m c d S k K : ℕ}

def levels (n : ℕ) := Nat.log 2 (n+2)

def overhead (c k l : ℕ) := (terms k + 1)^2 * (1 + c * 2^32 * l^4)

theorem width_bound (a : Chain n m c) {t j : ℕ} (hj : j ≤ 32 + 10*t) :
    a.w j ≤ c * 2^32 * (levels n)^4 * 1024^t := by
  refine (a.width j).trans ?_
  calc
    _ ≤ c * 2^(32+10*t) * (levels n)^4 := by unfold levels; gcongr; norm_num
    _ = _ := by
      rw [pow_add, pow_mul 2 10, show (2:ℕ)^10 = 1024 by decide]
      ring

theorem block_bound (a : Chain n m c) {t j V : ℕ} (hv : V ≤ terms k + 1)
    (hj : j ≤ 32 + 10*t) :
    blockWidth n V (a.w j) ≤ n * overhead c k (levels n) * 1024^t := by
  have hh : V ≤ (terms k+1)^2 * 1024^t := by
    refine hv.trans (le_trans ?_ (Nat.le_mul_of_pos_right _ (by positivity)))
    nlinarith
  unfold blockWidth overhead
  calc
    _ ≤ n * ((terms k+1)^2 * 1024^t +
          (terms k+1)^2 * (c * 2^32 * levels n ^ 4 * 1024^t)) := by
      exact Nat.mul_le_mul_left _ (Nat.add_le_add hh
        (Nat.mul_le_mul (Nat.pow_le_pow_left hv _) (width_bound a hj)))
    _ = _ := by ring

theorem message_bound (a : Chain n m c) (b : Batches (Node d) (Fin S))
    (hw : (∑ u, b.groups u * 1024 ^ Tree.depth u) ≤ 2*(d+1)*S) (k : ℕ) :
    messageBits a b k ≤ 321 * n * overhead c k (levels n) * (d+1) * S := by
  let L := n * overhead c k (levels n)
  have h0 : blockWidth n 1 (a.w 0) ≤ L := by
    simpa [L] using block_bound (k:=k) (t:=0) (V:=1) (j:=0) a (by omega) (by decide)
  have hu (u : Node d) :
      (∑ i, blockWidth n (terms k) (a.w (stage u i)) * b.groups u) * 5 ≤
        160 * L * (b.groups u * 1024 ^ Tree.depth u) := by
    calc
      _ ≤ (∑ _i : Fin 32, L * 1024 ^ Tree.depth u * b.groups u) * 5 := by
        apply Nat.mul_le_mul_right
        apply sum_le_sum
        intro i _
        exact Nat.mul_le_mul_right _ (block_bound (k:=k) a (by omega) (by unfold stage; omega))
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  unfold messageBits
  rw [Fintype.card_fin]
  calc
    _ ≤ L*S + ∑ u, 160 * L * (b.groups u * 1024 ^ Tree.depth u) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ h0) (sum_le_sum (fun u _ => hu u))
    _ ≤ L * (d+1) * S + 160 * L * (2*(d+1)*S) := by
      rw [← mul_sum]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))
        (Nat.mul_le_mul_left _ hw)
    _ = _ := by unfold L; ring

theorem control_bound (b : Batches (Node d) (Fin S))
    (hw : (∑ u, b.groups u * 1024 ^ Tree.depth u) ≤ 2*(d+1)*S) (k : ℕ) :
    b.controlBits k ≤ 2*(d+1)*S*k + S := by
  unfold Batches.controlBits
  rw [← sum_mul, Fintype.card_fin]
  refine Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_trans ?_ hw)) _
  exact sum_le_sum fun u _ => Nat.le_mul_of_pos_right _ (by positivity)

end Disclosure

end

end Part

/- Bridge.Size -/
section Part

/-!
# Width of the publication mask

A port of stage j has a width proportional to the location's weight,
which dominates 2^j. The bound sums these weights over batches, with
no further dependence on the number of paths.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators
open Retrieval (Chain)

variable {J W I : Type} {t m B n c k : ℕ}

def arity (k t : ℕ) := 2^t * (k+1)^t

def overhead (c k t l : ℕ) := (arity k t + 1)^2 * (1 + c * l^4)

theorem block_bound {j V T : ℕ} (a : Chain n m c) (hv : V ≤ arity k t + 1)
    (hj : 2^j ≤ T) :
    blockWidth n V (a.w j) ≤ n * overhead c k t (levels n) * T := by
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hj
  have hh : V ≤ (arity k t+1)^2 * T := by
    refine hv.trans (le_trans ?_ (Nat.le_mul_of_pos_right _ ht))
    nlinarith
  have hw : a.w j ≤ c * levels n ^ 4 * T := by
    refine (a.width j).trans ?_
    unfold levels
    rw [mul_right_comm _ _ T]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj)
  unfold blockWidth overhead
  calc
    _ ≤ n * ((arity k t+1)^2 * T +
          (arity k t+1)^2 * (c * levels n ^ 4 * T)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hh
        (Nat.mul_le_mul (Nat.pow_le_pow_left hv _) hw))
    _ = _ := by ring

namespace Layout

variable [Fintype I] [Fintype J] [DecidableEq J] (L : Layout J W t m B)
  (a : Chain n (m+1) c) (b : Batches J I)

def messageBits (k : ℕ) :=
  blockWidth n 1 (a.w 0) * Fintype.card I +
    ∑ u, ∑ i, blockWidth n (arity k t) (a.w (L.stage u i)) * b.groups u

set_option synthInstance.maxSize 8192 in
instance messageFintype (k : ℕ) : Fintype (L.Message a b k) := by
  unfold Message
  infer_instance

set_option synthInstance.maxSize 8192 in
theorem message_card (k : ℕ) :
    Fintype.card (L.Message a b k) = 2 ^ L.messageBits a b k := by
  unfold Message messageBits blockWidth arity
  rw [Fintype.card_prod, Fintype.card_fun, card_pack, Fintype.card_unit, Fintype.card_pi,
    ← pow_mul, pow_add, ← prod_pow_eq_pow_sum]
  refine congrArg (Nat.mul _) ?_
  apply prod_congr rfl
  intro u _
  rw [Fintype.card_pi, ← prod_pow_eq_pow_sum]
  simp only [Fintype.card_fin, Fintype.card_fun, card_pack, card_term, ← pow_mul]

omit [DecidableEq J] in
theorem message_bound (T : J → ℕ) (hw : ∀ u i, 2 ^ L.stage u i ≤ T u) (k : ℕ) :
    L.messageBits a b k ≤
      n * overhead c k t (levels n) * (Fintype.card I + B * ∑ u, b.groups u * T u) := by
  let R := n * overhead c k t (levels n)
  have h0 : blockWidth n 1 (a.w 0) ≤ R := by
    simpa [R] using block_bound (k:=k) (t:=t) (V:=1) (j:=0) (T:=1) a (by omega) (by decide)
  have hu (u : J) :
      (∑ i, blockWidth n (arity k t) (a.w (L.stage u i)) * b.groups u) ≤
        B * R * (b.groups u * T u) := by
    calc
      _ ≤ ∑ _i : Fin B, R * T u * b.groups u := by
        apply sum_le_sum
        intro i _
        exact Nat.mul_le_mul_right _ (block_bound (k:=k) (t:=t) a (by omega) (hw u i))
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  unfold messageBits
  calc
    _ ≤ R * Fintype.card I + ∑ u, B * R * (b.groups u * T u) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ h0) (sum_le_sum (fun u _ => hu u))
    _ = _ := by rw [← mul_sum]; unfold R; ring

end Layout

theorem control_bound [Fintype I] [Fintype J] (b : Batches J I)
    (T : J → ℕ) (ht : ∀ u, 1 ≤ T u) (k : ℕ) :
    controlBits b k ≤ (∑ u, b.groups u * T u) * k + Fintype.card I := by
  unfold controlBits
  rw [← sum_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _
    (sum_le_sum fun u _ => Nat.le_mul_of_pos_right _ (ht u))) _

end Bridge

end

end Part

/- Bridge.Cost -/
section Part

/-!
# Resource estimates

The weighted number of groups is at most K times L times S, where
L is the address logarithm and S the number of slots. Alice's list
index depends logarithmically on the alphabet bit counts, while the
publication uses a polynomial in L for each weighted batch.
-/

noncomputable section
namespace Bridge.Cost
open Disclosure Finset
open scoped Classical BigOperators

variable {K D B t n L S u : ℕ}

def control (K D : ℕ) := K*D + 1

theorem control_le (hL : 1 ≤ L) (hu : u ≤ K*L*S*(D*L) + S) :
    u ≤ control K D * L^2 * S := by
  refine hu.trans ?_
  calc
    _ ≤ K*L*S*(D*L) + L^2*S := Nat.add_le_add_left
      (Nat.le_mul_of_pos_left _ (by positivity)) _
    _ = _ := by unfold control; ring

theorem alphabet_log (B : ℕ) (hL : 1 ≤ L) (hs : L ≤ S) (hu : u ≤ K*L*S*(D*L) + S) :
    Nat.log 2 (u + (B+1)*S*S + 11) ≤ control K D + B + 12 + 3*S := by
  have hS : 1 ≤ S := hL.trans hs
  have h3 : S^3 ≤ 2^(3*S) := by
    refine (Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 2) : S < 2^S).le _).trans ?_
    rw [← pow_mul, mul_comm]
  have h2 : S^2 ≤ 2^(3*S) :=
    (Nat.pow_le_pow_right hS (by decide : 2 ≤ 3)).trans h3
  have hc : u ≤ control K D * 2^(3*S) := by
    refine (control_le hL hu).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _))
      (by rw [← pow_succ]; exact h3))
  have hw : (B+1)*S*S ≤ (B+1)*2^(3*S) := by
    rw [mul_assoc, ← sq]
    exact Nat.mul_le_mul_left _ h2
  have h : u + (B+1)*S*S + 11 ≤ 2^(control K D + B + 12 + 3*S) := by
    rw [pow_add]
    refine le_trans (b := (control K D + B + 12)*2^(3*S)) ?_
      (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by decide)).le)
    have hpos : 0 < 2^(3*S) := by positivity
    simp only [add_mul, one_mul] at hw ⊢
    omega
  exact (Nat.log_mono_right h).trans_eq (Nat.log_pow (by decide) _)

def alice (C : ℝ) (B K D : ℕ) := 20000 * (⌈C⌉₊+1) + control K D + B + 58

theorem alice_le (C : ℝ) (B : ℕ) (hL : 1 ≤ L) (hs : L ≤ S) (hu : u ≤ K*L*S*(D*L) + S) :
    CDS.baseWidth u ((B+1)*S*S) (Model.limit C S) ≤ alice C B K D * S := by
  have h := alphabet_log B hL hs hu
  have ht := Nat.le_mul_of_pos_right (control K D + B + 55) (hL.trans hs)
  unfold CDS.baseWidth Model.limit alice
  simp only [add_mul, mul_add, one_mul, mul_one, mul_assoc] at *
  omega

theorem overhead_le (c D t : ℕ) (hL : 1 ≤ L) :
    Bridge.overhead c (D*L) t L ≤ Bridge.overhead c D t 1 * L^(2*t+4) := by
  have ht : arity (D*L) t + 1 ≤ (arity D t + 1)*L^t := by
    unfold arity
    rw [add_mul, mul_assoc, ← mul_pow (D+1) L, one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show D*L+1 ≤ (D+1)*L by rw [add_mul, one_mul]; omega) _)) (one_le_pow₀ hL)
  have hw : 1 + c * L^4 ≤ (1+c*1^4)*L^4 := by
    rw [one_pow, mul_one, add_mul, one_mul]
    exact Nat.add_le_add_right (one_le_pow₀ hL) _
  unfold Bridge.overhead
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left ht 2) hw).trans_eq ?_
  rw [mul_pow _ _ 2, ← pow_mul L, mul_comm t 2, pow_add L, mul_mul_mul_comm]

def bob (B K D c t : ℕ) := Bridge.overhead c D t 1 * (1+B*K)

theorem bob_le {b V c : ℕ} (hL : 1 ≤ L) (hv : V ≤ K*L*S)
    (hb : b ≤ n * Bridge.overhead c (D*L) t L * (S + B * V)) :
    b ≤ bob B K D c t * (n+1)*L^(2*t+5)*S := by
  have hh : S + B*V ≤ (1+B*K)*L*S := by
    refine (Nat.add_le_add (Nat.le_mul_of_pos_left S hL) (Nat.mul_le_mul_left B hv)).trans_eq ?_
    ring
  refine hb.trans ?_
  calc
    _ ≤ (n+1) * (Bridge.overhead c D t 1 * L^(2*t+4)) * ((1+B*K)*L*S) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (overhead_le c D t hL)) hh
    _ = _ := by unfold bob; rw [show 2*t+5 = 2*t+4+1 by omega, pow_succ L]; ring

def combined (C : ℝ) (B K D c t : ℕ) :=
  2*alice C B K D + 2*bob B K D c t + control K D + 40

theorem total {C : ℝ} {a b c : ℕ} (hL : 1 ≤ L) (hs : L ≤ S)
    (hu : u ≤ K*L*S*(D*L) + S)
    (ha : a ≤ alice C B K D * S)
    (hb : b ≤ bob B K D c t * (n+1)*L^(2*t+5)*S) :
    a ≤ combined C B K D c t * S ∧
    a + b + (b + u + a + 40) ≤ combined C B K D c t * (n+1)*L^(2*t+5)*S := by
  let T := (n+1)*L^(2*t+5)*S
  have ht : S ≤ T := Nat.le_mul_of_pos_left _ (by positivity)
  have h1 : a ≤ alice C B K D * T := ha.trans (Nat.mul_le_mul_left _ ht)
  have h2 : b ≤ bob B K D c t * T := by simpa only [T, mul_assoc] using hb
  have h3 : u ≤ control K D * T := by
    refine (control_le hL hu).trans ?_
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right hL (by omega : 2 ≤ 2*t+5)).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  have ht' : 1 ≤ T := hL.trans (hs.trans ht)
  constructor
  · exact ha.trans (Nat.mul_le_mul_right _ (by unfold combined; omega))
  · rw [mul_assoc (combined _ _ _ _ _ _) _ (L^(2*t+5)), mul_assoc]
    change _ ≤ combined C B K D c t * T
    unfold combined
    simp only [add_mul, mul_assoc] at h2 h3 ⊢
    omega

end Bridge.Cost

end

end Part

/- Bridge.Stages -/
section Part

/-!
# Laying out a list of stages

Each path goes through one segment per stage and ends with a 32-bit
chain. Only the first 31 terminal bits need to be recorded. A shared
initial segment is read from any path using consistency of the answers.
-/

noncomputable section
namespace Bridge.Stages
open Disclosure Finset Staged
open scoped Classical BigOperators

variable {B t : ℕ} {s : Step} {ss : Seq} (P : Plan t)

/-- The associativity convenient for splitting the domain at each stage. -/
def roles : Seq → ℕ
  | [] => 32
  | s :: ss => s.len + roles ss

theorem roles_eq (ss : Seq) : roles ss = span ss + 32 := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [roles, span, ih, add_assoc]

abbrev Place (ss : Seq) (t B : ℕ) := Layout (Node ss) (Word ss) t (roles ss) B

def terminal (hB : 32 ≤ B) : Place [] t B where
  Path := Unit
  edge _ i := ((), Fin.castLE hB i)
  stage _ i := i.val + 1
  mark _ i d := (P.leaf d).val = i.val
  make v := fun i : Fin 31 => v () i.castSucc
  aligned _ _ := rfl

theorem translate_last (θ δ : F) (z : Tree.Leaf) (v : Fin 32 → F)
    (hv : (∑ i, v i) = θ) (i : Fin 32) :
    Tree.leafBit (θ - δ) (z + fun j : Fin 31 => v j.castSucc) i =
      Tree.leafBit (-δ) z i + v i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.sum_univ_castSucc] at hv
    simp only [Tree.leafBit, Fin.lastCases_last, Pi.add_apply, sum_add_distrib]
    rw [← hv]
    abel
  · simp [Tree.leafBit]

theorem terminal_local (hB : 32 ≤ B) : (terminal P hB).Local (model P []) := by
  intro D v v' θ θ' _ _ hv hv' h δ z
  change Tree.Leaf at z
  change Unit → Fin 32 → F at v v'
  let i := P.leaf (D ())
  have he : v () i = v' () i := by
    refine h () i rfl ?_
    intro j hj hm
    change i.val = j.val at hm
    exact hj.ne (Fin.ext hm.symm)
  change Tree.stop (Tree.leafBit (θ - δ) (z + fun j : Fin 31 => v () j.castSucc) i) =
    Tree.stop (Tree.leafBit (θ' - δ) (z + fun j : Fin 31 => v' () j.castSucc) i)
  rw [translate_last θ δ z _ (hv ()), translate_last θ' δ z _ (hv' ()), he]

def stage (s : Step) (L : Place ss t B) (u : Node (s :: ss)) (i : Fin B) : ℕ :=
  match (u : Option (Branch s × Node ss)) with
  | none => i.val + 1
  | some (_, a) => s.len + L.stage a i

def mark (s : Step) (L : Place ss t B) (u : Node (s :: ss)) (i : Fin B) (d : Bits t) :
    Prop :=
  match (u : Option (Branch s × Node ss)) with
  | none => (P.choose s d).map Fin.val = some i.val
  | some (_, a) => L.mark a i d

def edge (hl : s.len ≤ B) (L : Place ss t B)
    (a : Branch s × L.Path) : Fin (s.len + roles ss) → Node (s :: ss) × Fin B :=
  Fin.addCases (fun k => (none, Fin.castLE hl k))
    (fun k => (some (a.1,(L.edge a.2 k).1), (L.edge a.2 k).2))

theorem aligned (hl : s.len ≤ B) (L : Place ss t B) (a : Branch s × L.Path)
    (i : Fin (s.len + roles ss)) :
    stage s L (edge hl L a i).1 (edge hl L a i).2 = i.val + 1 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [stage, edge]
  · simp [stage, edge, L.aligned, add_assoc]

def front (L : Place ss t B) (a : Branch s × L.Path)
    (v : Branch s × L.Path → Fin (s.len + roles ss) → F) : Segment s :=
  fun i => v a (Fin.castAdd (roles ss) i)

def rest (L : Place ss t B) (v : Branch s × L.Path → Fin (s.len + roles ss) → F)
    (b : Branch s) (a : L.Path) (i : Fin (roles ss)) : F :=
  v (b,a) (Fin.natAdd s.len i)

def split (hl : s.len ≤ B) (L : Place ss t B) (a : Branch s × L.Path) :
    Place (s :: ss) t B where
  Path := Branch s × L.Path
  edge := edge hl L
  stage := stage s L
  mark := mark P s L
  make v := (front L a v, fun b => L.make (rest L v b))
  aligned := aligned hl L

end Bridge.Stages

end

end Part

/- Bridge.Split -/
section Part

/-!
# Locality at a split

If the shared segment is marked, every path stops there. Otherwise its
sum becomes the common parity offset for all children. Restriction to
a child preserves both prefix consistency and first-mark agreement.
-/

noncomputable section
namespace Bridge.Stages
open Disclosure Finset Staged
open scoped Classical BigOperators

variable {B t : ℕ} {s : Step} {ss : Seq} {P : Plan t} {hl : s.len ≤ B} {L : Place ss t B}
  {a : Branch s × L.Path}

abbrev Values (s : Step) (L : Place ss t B) :=
  Branch s × L.Path → Fin (s.len + roles ss) → F

variable {v v' : Values s L} {D : Staged.Draw (s :: ss) t}

theorem front_all (h : (split P hl L a).Consistent v) (b : Branch s × L.Path)
    (i : Fin s.len) : v b (Fin.castAdd (roles ss) i) = front L a v i := by
  refine h b a _ ?_
  intro j hj
  change Fin (s.len + roles ss) at j
  revert hj
  refine Fin.addCases (fun k _ => ?_) (fun k hk => ?_) j
  · simp [split, edge]
  · change s.len + k.val ≤ i.val at hk
    omega

theorem rest_consistent (h : (split P hl L a).Consistent v) (b : Branch s) :
    L.Consistent (rest L v b) := by
  intro c d i he
  refine h (b,c) (b,d) (Fin.natAdd s.len i) ?_
  intro j hj
  change Fin (s.len + roles ss) at j
  revert hj
  refine Fin.addCases (fun k _ => ?_) (fun k hk => ?_) j
  · simp [split, edge]
  · have hb : k ≤ i := (Fin.natAdd_le_natAdd_iff s.len).mp hk
    simp [split, edge, he k hb]

theorem rest_parity (h : (split P hl L a).Consistent v) {θ : F}
    (hs : ∀ c, ∑ i, v c i = θ) (b : Branch s) (c : L.Path) :
    ∑ i, rest L v b c i = θ - ∑ i, front L a v i := by
  have he := hs (b,c)
  rw [Fin.sum_univ_add] at he
  simp_rw [front_all h] at he
  exact eq_sub_of_add_eq' he

theorem root_marked (hl : s.len ≤ B) (a c : Branch s × L.Path) (i : Fin s.len) :
    (split P hl L a).marked D c (Fin.castAdd (roles ss) i) ↔ P.choose s (D none) = some i := by
  simp only [Layout.marked, split, edge, Fin.addCases_left, mark, Fin.val_castLE]
  cases h : P.choose s (D none) with
  | none => simp
  | some j => simp [Fin.ext_iff]

theorem child_marked (hl : s.len ≤ B) (a : Branch s × L.Path) (b : Branch s)
    (c : L.Path) (i : Fin (roles ss)) :
    (split P hl L a).marked D (b,c) (Fin.natAdd s.len i) ↔ L.marked (below D b) c i := by
  simp [Layout.marked, split, edge, mark, below]

def Agrees (P : Plan t) (hl : s.len ≤ B) (L : Place ss t B) (a : Branch s × L.Path)
    (D : Staged.Draw (s :: ss) t) (v v' : Values s L) : Prop :=
  ∀ c i, (split P hl L a).marked D c i →
    (∀ j < i, ¬ (split P hl L a).marked D c j) → v c i = v' c i

theorem front_equal (h : Agrees P hl L a D v v') {i : Fin s.len}
    (hi : P.choose s (D none) = some i) : front L a v i = front L a v' i := by
  refine h a _ ((root_marked hl a a i).mpr hi) ?_
  intro j hj
  change Fin (s.len + roles ss) at j
  revert hj
  refine Fin.addCases (fun k hk hm => ?_) (fun k hk _ => ?_) j
  · have he := (root_marked hl a a k).mp hm
    have := Option.some.inj (he.symm.trans hi)
    exact hk.ne (congrArg (Fin.castAdd (roles ss)) this)
  · change s.len + k.val < i.val at hk
    omega

theorem rest_equal (h : Agrees P hl L a D v v') (hn : P.choose s (D none) = none)
    (b : Branch s) (c : L.Path) (i : Fin (roles ss)) (hi : L.marked (below D b) c i)
    (he : ∀ j < i, ¬ L.marked (below D b) c j) :
    rest L v b c i = rest L v' b c i := by
  refine h (b,c) _ ((child_marked hl a b c i).mpr hi) ?_
  intro j hj
  change Fin (s.len + roles ss) at j
  revert hj
  refine Fin.addCases (fun k _ hm => ?_) (fun k hk hm => ?_) j
  · have hh := (root_marked hl a (b,c) k).mp hm
    simp [hn] at hh
  · exact he k ((Fin.natAdd_lt_natAdd_iff s.len).mp hk) ((child_marked hl a b c k).mp hm)

end Bridge.Stages

end

end Part

/- Bridge.Local -/
section Part

/-!
# An aligned layout for every schedule

Each location has B ports, with unused suffix ports left unmarked.
The cost of all ports at a location is bounded using its start stage.
-/

noncomputable section
namespace Bridge.Stages
open Disclosure Finset Staged
open scoped Classical BigOperators

variable {B t : ℕ} {s : Step} {ss : Seq} {P : Plan t} {L : Place ss t B}

theorem split_local (hl : s.len ≤ B) (a : Branch s × L.Path) (h : L.Local (model P ss)) :
    (split P hl L a).Local (model P (s :: ss)) := by
  intro D v v' θ θ' hv hv' hθ hθ' he δ z
  change Values s L at v v'
  change Segment s × (Branch s → Word ss) at z
  change Agrees P hl L a D v v' at he
  change suffix P (ss := s :: ss) (θ - δ) D
      (z.1 + front L a v, fun b => z.2 b + L.make (rest L v b)) =
    suffix P (ss := s :: ss) (θ' - δ) D
      (z.1 + front L a v', fun b => z.2 b + L.make (rest L v' b))
  cases hc : P.choose s (D none) with
  | some i => simp only [suffix, hc, Pi.add_apply, front_equal he hc]
  | none =>
    simp only [suffix, hc, Pi.add_apply, sum_add_distrib]
    apply prod_congr rfl
    intro b _
    rw [show θ - δ - ((∑ i, z.1 i) + ∑ i, front L a v i) =
      θ - (∑ i, front L a v i) - (δ + ∑ i, z.1 i) by abel,
      show θ' - δ - ((∑ i, z.1 i) + ∑ i, front L a v' i) =
      θ' - (∑ i, front L a v' i) - (δ + ∑ i, z.1 i) by abel]
    exact h (below D b) _ _ _ _ (rest_consistent hv b) (rest_consistent hv' b)
      (rest_parity hv hθ b) (rest_parity hv' hθ' b) (rest_equal he hc b)
      (δ + ∑ i, z.1 i) (z.2 b)

/-- Uniform restrictions on the finite stage alphabet. -/
def Regular (B : ℕ) (ss : Seq) : Prop :=
  ∀ s ∈ ss, 1 ≤ s.len ∧ s.len ≤ B ∧ 1 ≤ s.ar ∧ s.ar ≤ B

theorem Regular.tail (h : Regular B (s :: ss)) : Regular B ss :=
  fun i hi => h i (List.mem_cons_of_mem _ hi)

theorem Regular.head (h : Regular B (s :: ss)) :
    1 ≤ s.len ∧ s.len ≤ B ∧ 1 ≤ s.ar ∧ s.ar ≤ B :=
  h s List.mem_cons_self

def weight (B : ℕ) {ss : Seq} (u : Node ss) := 2 ^ (1 + B + start u)

theorem layout (P : Plan t) (hB : 32 ≤ B) (hs : Regular B ss) :
    ∃ L : Place ss t B, Nonempty L.Path ∧ L.Local (model P ss) ∧
      ∀ u i, L.stage u i ≤ 1 + B + start u := by
  induction ss with
  | nil =>
    refine ⟨terminal P hB, ⟨()⟩, terminal_local P hB, ?_⟩
    intro u i
    change i.val + 1 ≤ _
    omega
  | cons s ss ih =>
    obtain ⟨L,⟨a⟩,hL,hw⟩ := ih hs.tail
    let x : Branch s × L.Path := (⟨0,hs.head.2.2.1⟩,a)
    refine ⟨split P hs.head.2.1 L x, ⟨x⟩, split_local _ _ hL, ?_⟩
    intro u i
    change Option (Branch s × Node ss) at u
    cases u with
    | none =>
      change i.val + 1 ≤ _
      omega
    | some bi =>
      obtain ⟨b,v⟩ := bi
      change s.len + L.stage v i ≤ 1 + B + (s.len + start v)
      have := hw v i
      omega

end Bridge.Stages

end

end Part

/- Bridge.Volume -/
section Part

/-!
# Cardinalities of staged trees

The number of leaves times two to the total segment length dominates
both the location count and the number of segments, including the final
chains. It grows by a factor of at least two at every step.
-/

noncomputable section
namespace Bridge.Stages
open Disclosure Finset Staged
open scoped Classical BigOperators

variable {B : ℕ} {s : Step} {ss : Seq}

def volume (ss : Seq) : ℕ := leaves ss * 2 ^ span ss

def factor (s : Step) : ℕ := s.ar * 2 ^ s.len

@[simp] theorem volume_nil : volume [] = 1 := rfl

theorem volume_cons (s : Step) (ss : Seq) : volume (s :: ss) = factor s * volume ss := by
  unfold volume factor
  rw [span, leaves, pow_add]
  ring

theorem factor_pos (h : Regular B (s :: ss)) : 0 < factor s :=
  Nat.mul_pos h.head.2.2.1 (by positivity)

theorem volume_pos (h : Regular B ss) : 0 < volume ss := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    rw [volume_cons]
    exact Nat.mul_pos (factor_pos h) (ih h.tail)

theorem scale_pos (h : Regular B ss) (u : Node ss) : 0 < scale u := by
  induction ss with
  | nil => exact Nat.zero_lt_one
  | cons s ss ih =>
    change Option (Branch s × Node ss) at u
    cases u with
    | none => exact Nat.zero_lt_one
    | some bi =>
      obtain ⟨b,v⟩ := bi
      exact Nat.mul_pos (factor_pos h) (ih h.tail v)

private theorem child_add (h : Regular B (s :: ss)) :
    1 + s.ar * volume ss ≤ volume (s :: ss) := by
  have hh : 2 ≤ 2 ^ s.len := by
    exact (show 2 = 2^1 by rfl).le.trans (Nat.pow_le_pow_right (by decide) h.head.1)
  have hv := Nat.mul_pos h.head.2.2.1 (volume_pos h.tail)
  rw [volume_cons, factor]
  calc
    _ ≤ s.ar * 2 * volume ss := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)

theorem node_card (h : Regular B ss) : Fintype.card (Node ss) ≤ volume ss := by
  induction ss with
  | nil =>
    change Fintype.card Unit ≤ 1
    exact (Fintype.card_unit).le
  | cons s ss ih =>
    change Fintype.card (Option (Branch s × Node ss)) ≤ _
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, add_comm]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (ih h.tail)) 1).trans (child_add h)

theorem word_card (hB : 32 ≤ B) (h : Regular B ss) :
    Fintype.card (Word ss) ≤ 2 ^ (B * volume ss) := by
  induction ss with
  | nil =>
    change Fintype.card Tree.Leaf ≤ _
    rw [card_bits, volume_nil, mul_one]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  | cons s ss ih =>
    change Fintype.card (Segment s × (Branch s → Word ss)) ≤ _
    rw [Fintype.card_prod, card_bits, Fintype.card_fun, Fintype.card_fin]
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ih h.tail) s.ar)) ?_
    rw [← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ B + B * volume ss * s.ar := Nat.add_le_add_right h.head.2.1 _
      _ = B * (1 + s.ar * volume ss) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (child_add h)

theorem words_card {S : ℕ} (hB : 32 ≤ B) (h : Regular B ss) (hv : volume ss ≤ S) :
    Fintype.card (Fin S → Full (Word ss)) ≤ 2 ^ ((B+1)*S*S) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
    show Fintype.card F = _ from ZMod.card 2]
  refine le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (word_card hB h)) _) ?_
  rw [← pow_succ', ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_right
  rw [add_mul, one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hv) ((volume_pos h).trans_le hv)

end Bridge.Stages

end

end Part

/- Bridge.Groups -/
section Part

/-!
# Grouping slots by scale

At each location a batch holds at most its scale in slots. Passing to
a child divides the effective number of slots by the product of the
branching and the increase in mask width. The resulting weighted sum
costs at most twice the slot count per level.
-/

noncomputable section
namespace Bridge.Stages
open Disclosure Finset Staged
open scoped Classical BigOperators

variable {B S : ℕ} {s : Step} {ss : Seq}

def batches (ss : Seq) (S : ℕ) : Batches (Node ss) (Fin S) where
  groups u := S / scale u + 1
  bucket u i := ⟨i.val / scale u, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩

theorem batch_size (h : Regular B ss) (u : Node ss) (g : Fin ((batches ss S).groups u)) :
    (univ.filter fun i => (batches ss S).bucket u i = g).card ≤ scale u := by
  let m := scale u
  have hm : 0 < m := scale_pos h u
  change _ ≤ m
  rw [← card_range m]
  apply card_le_card_of_injOn (fun i : Fin S => i.val % m)
  · intro i _
    exact mem_range.mpr (Nat.mod_lt i.val hm)
  · intro i hi i' hi' h
    have hq : i.val / m = i'.val / m :=
      congrArg Fin.val ((mem_filter.mp hi).2.trans (mem_filter.mp hi').2.symm)
    change i.val % m = i'.val % m at h
    apply Fin.ext
    calc i.val = i.val % m + m * (i.val / m) := (Nat.mod_add_div i.val m).symm
      _ = i'.val % m + m * (i'.val / m) := by rw [hq, h]
      _ = i'.val := Nat.mod_add_div i'.val m

theorem capacity {C : ℝ} (h : Regular B ss) (hc : 1 ≤ C)
    (u : Node ss) (g : Fin ((batches ss S).groups u)) :
    ((univ.filter fun i => (batches ss S).bucket u i = g).card : ℝ) *
      (C / (scale u : ℝ)) ≤ C := by
  have h0 : (0:ℝ) < scale u := by exact_mod_cast scale_pos h u
  rw [← mul_div_assoc, div_le_iff₀ h0, mul_comm C]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast batch_size h u g) (by linarith)

def load (ss : Seq) (S : ℕ) := ∑ u, (batches ss S).groups u * 2 ^ start u

theorem load_cons (s : Step) (ss : Seq) (S : ℕ) :
    load (s :: ss) S = S + 1 + factor s * load ss (S / factor s) := by
  change (∑ u : Option (Branch s × Node ss),
    (S / scale (ss := s :: ss) u + 1) * 2 ^ start (ss := s :: ss) u) = _
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  change (S / 1 + 1) * 2 ^ 0 + (∑ _ : Branch s, ∑ u : Node ss,
    (S / (factor s * scale u) + 1) * 2 ^ (s.len + start u)) = _
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.div_one, pow_zero, mul_one]
  congr 1
  change _ = (s.ar * 2 ^ s.len) * (∑ u : Node ss, (S / factor s / scale u + 1) * 2 ^ start u)
  rw [mul_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  rw [Nat.div_div_eq_div_mul, pow_add]
  ring

theorem load_bound (h : Regular B ss) (hv : volume ss ≤ S) :
    load ss S ≤ 2 * (span ss + 1) * S := by
  induction ss generalizing S with
  | nil =>
    change (∑ _ : Unit, (S / 1 + 1) * 2 ^ 0) ≤ 2 * (0 + 1) * S
    simp only [Nat.div_one, pow_zero, mul_one, Fintype.sum_unique]
    rw [volume_nil] at hv
    omega
  | cons s ss ih =>
    have hv' : volume ss ≤ S / factor s := by
      rw [Nat.le_div_iff_mul_le (factor_pos h), mul_comm, ← volume_cons]
      exact hv
    have hS := (volume_pos h).trans_le hv
    have h1 := h.head.1
    rw [load_cons, span]
    calc
      _ ≤ 2*S + factor s * (2*(span ss+1)*(S / factor s)) :=
        Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (ih h.tail hv'))
      _ = 2*S + 2*(span ss+1)*(factor s * (S / factor s)) := by ring
      _ ≤ 2*S + 2*(span ss+1)*S :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)) _
      _ ≤ _ := by nlinarith

theorem weighted_groups {K L : ℕ} (h : Regular B ss) (hv : volume ss ≤ S)
    (hL : 1 ≤ L) (hs : span ss ≤ K * L) :
    (∑ u, (batches ss S).groups u * weight B u) ≤
      (2 ^ (1+B) * 2 * (K+1)) * L * S := by
  have he (u : Node ss) : (batches ss S).groups u * weight B u =
      2 ^ (1+B) * ((batches ss S).groups u * 2 ^ start u) := by
    rw [weight, pow_add]
    ring
  simp_rw [he]
  rw [← mul_sum]
  calc
    _ ≤ 2 ^ (1+B) * (2 * (span ss + 1) * S) := Nat.mul_le_mul_left _ (load_bound h hv)
    _ ≤ 2 ^ (1+B) * (2 * ((K+1)*L) * S) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (by rw [add_mul, one_mul]; omega)))
    _ = _ := by ring

end Bridge.Stages

end

end Part

/- Bridge.Seed -/
section Part

/-!
# Logarithmic seed length

Let X be a power of two larger than the total number of locations
and batches. We target error 1/X per location and choose a clipping
threshold and a seed alphabet of fixed polynomial size in X.
-/

noncomputable section
namespace Bridge
open Disclosure Finset Staged
open scoped Classical BigOperators

variable {K L S k A : ℕ} {p C X : ℝ}

private theorem seed_accuracy (hp : 1 < p) (hA : (p-1)⁻¹ ≤ (A:ℝ))
    (hX : 16 ≤ X) (hC : Real.exp C ≤ X)
    (hk : (Fintype.card (Seed k):ℝ) = X^(5*A) * X^5)
    (g : ℕ) (hg : (g:ℝ) ≤ X) :
    Accuracy g (Fintype.card (Seed k)) C p (X^(5*A)) (1/X) := by
  have hx : 0 < X := by linarith
  have hx' : 1 ≤ X := by linarith
  have he : X ^ (5:ℕ) ≤ (X^(5*A))^(p-1) := by
    have ha := (inv_le_iff_one_le_mul₀ (by linarith : 0 < p-1)).mp hA
    rw [← Real.rpow_natCast_mul hx.le, ← Real.rpow_natCast X 5]
    apply Real.rpow_le_rpow_of_exponent_le hx'
    push_cast
    linarith
  refine ⟨by positivity, (div_le_one hx).mpr hx', by positivity, ?_, ?_⟩
  · calc
      _ ≤ X * (X / X^(5:ℕ)) := by gcongr
      _ ≤ _ := by
        field_simp
        linarith
  · rw [hk]
    calc
      _ ≤ X * (X^(5*A) / (X^(5*A)*X^5)) := by gcongr
      _ ≤ _ := by
        field_simp
        nlinarith

/-- A single seed coefficient works for every address length and schedule. -/
theorem seed_length (K : ℕ) (C : ℝ) (hp : 1 < p) :
    ∃ D : ℕ, ∀ L S : ℕ, 1 ≤ L → S ≤ 2^(K*L) →
      ∃ H ε : ℝ, (S:ℝ) * ε ≤ 1/10000 ∧ 0 < ε ∧
        ∀ g ≤ S+1, Accuracy g (Fintype.card (Seed (D*L))) C p H ε := by
  obtain ⟨A,hA⟩ := exists_nat_gt (max (Real.exp C) ((p-1)⁻¹))
  have hC := (max_lt_iff.mp hA).1
  have ha := (max_lt_iff.mp hA).2
  refine ⟨(K+A+16) * (5*A+5), fun L S hL hS => ?_⟩
  let d := (K+A+16)*L
  let X := (2:ℝ)^d
  have hd : K*L + 16 ≤ d := by unfold d; rw [add_mul, add_mul]; omega
  have hX : 10000 * ((S:ℝ)+1) ≤ X := by
    have h : 10000 * (S+1) ≤ 2^d := by
      have hh : 1 ≤ 2^(K*L) := one_le_pow₀ (by decide)
      refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
      rw [pow_add]
      omega
    unfold X
    exact_mod_cast h
  have hx16 : 16 ≤ X := by linarith [Nat.cast_nonneg (α := ℝ) S]
  have hx : 0 < X := by linarith
  have hcx : Real.exp C ≤ X := by
    refine hC.le.trans ?_
    have h : A ≤ 2^d := by
      have had : A ≤ d := (show A ≤ K+A+16 by omega).trans
        (Nat.le_mul_of_pos_right _ hL)
      exact had.trans (Nat.lt_pow_self (by decide)).le
    unfold X
    exact_mod_cast h
  have hk : (Fintype.card (Seed ((K+A+16) * (5*A+5) * L)):ℝ) = X^(5*A) * X^5 := by
    rw [card_seed, Nat.cast_pow, Nat.cast_ofNat, mul_right_comm, pow_mul, pow_add]
  refine ⟨X^(5*A), 1/X, ?_, by positivity, fun g hg => ?_⟩
  · rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hx (by norm_num)]
    linarith
  · exact seed_accuracy hp ha.le hx16 hcx hk g
      (le_trans (by exact_mod_cast hg : (g:ℝ) ≤ S+1)
        (by linarith [Nat.cast_nonneg (α := ℝ) S]))

namespace Stages

theorem batch_valid {B D : ℕ} {ss : Seq} {H ε : ℝ} (h : Regular B ss)
    (hc : 1 ≤ C) (hv : volume ss ≤ S) (he : (S:ℝ) * ε ≤ 1/10000) (he' : 0 < ε)
    (ha : ∀ g ≤ S+1, Accuracy g (Fintype.card (Seed D)) C p H ε) :
    Bridge.Valid (batches ss S) C p (fun u => C / (scale u : ℝ)) D H ε where
  size := capacity h hc
  accuracy u := ha _ (Nat.add_le_add_right (Nat.div_le_self S (scale u)) 1)
  total := le_trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (node_card h).trans hv) he'.le) he

end Stages
end Bridge

end

end Part

/- Exact.Tails -/
section Part

/-!
# Products of independent tapes

Each coordinate may have its own finite tape space. We use this freedom to
condition each copy on a different message. The exponential moment bound
requires only the same upper bound on the error probability in every copy.
-/

noncomputable section

namespace CDS.Compiler
open scoped BigOperators Classical
open Finset

theorem avg_coord_product {I : Type} {K : I → Type} [Fintype I] [∀ i, Fintype (K i)]
    (f : ∀ i, K i → ℝ) :
    𝔼 t : (i : I) → K i, ∏ i, f i (t i) = ∏ i, 𝔼 x, f i x := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_pi, Nat.cast_prod, prod_div_distrib,
    Fintype.prod_sum]

theorem mass_pi {I O : Type} {K : I → Type} [Fintype I] [∀ i, Fintype (K i)]
    (W : ∀ i, K i → O) (z : I → O) :
    mass (fun t : (i : I) → K i => fun i => W i (t i)) z = ∏ i, mass (W i) (z i) := by
  let e : {t : (i : I) → K i // (fun i => W i (t i)) = z} ≃
      ((i : I) → {k : K i // W i k = z i}) := {
    toFun := fun t i => ⟨t.val i, congrFun t.property i⟩
    invFun := fun a => ⟨fun i => (a i).val, funext (fun i => (a i).property)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  unfold mass
  rw [Nat.card_congr e, Nat.card_pi, Nat.card_pi, Nat.cast_prod, Nat.cast_prod, prod_div_distrib]

/-- The probability of an event is the average of its indicator. -/
theorem mass_decide {R : Type} [Fintype R] (E : R → Prop) {hE : DecidablePred E} :
    mass (fun r => decide (E r)) true = 𝔼 r, if E r then (1:ℝ) else 0 := by
  rw [mass_eq_avg]
  apply Finset.expect_congr rfl
  intro r _
  by_cases h : E r <;> simp [h]

theorem avg_ite {R : Type} [Fintype R] [Nonempty R] (E : R → Prop) {hE : DecidablePred E}
    (a b : ℝ) :
    𝔼 r, (if E r then a else b) = b + (a - b) * 𝔼 r, (if E r then (1:ℝ) else 0) := by
  calc 𝔼 r, (if E r then a else b)
      = 𝔼 r, (b + (a - b) * (if E r then (1:ℝ) else 0)) := by
        apply Finset.expect_congr rfl
        intro r _
        by_cases h : E r <;> simp [h]
    _ = 𝔼 _r : R, b + 𝔼 r, (a - b) * (if E r then (1:ℝ) else 0) :=
        Finset.expect_add_distrib _ _ _
    _ = b + (a - b) * 𝔼 r, (if E r then (1:ℝ) else 0) := by
        rw [Fintype.expect_const, Finset.mul_expect]

/-- A bound that holds for every value of the first part of the tape holds
on average. -/
theorem mass_prod_le {U T : Type} [Fintype U] [Nonempty U] [Fintype T] (P : U → T → Prop)
    {hP : ∀ u, DecidablePred (P u)} (b : ℝ)
    (h : ∀ u, mass (fun t => decide (P u t)) true ≤ b) :
    mass (fun t : U × T => decide (P t.1 t.2)) true ≤ b := by
  rw [mass_eq_avg, avg_prod]
  calc _ ≤ 𝔼 _u : U, b := by
        apply Finset.expect_le_expect
        intro u _
        have hu := h u
        rw [mass_eq_avg] at hu
        exact hu
    _ = b := Fintype.expect_const b

/-- The law of a function of both parts of the tape is the average over the
first part. -/
theorem mass_fst {U T O : Type} [Fintype U] [Fintype T] (F : U → T → O) (z : O) :
    mass (fun t : U × T => F t.1 t.2) z = 𝔼 u, mass (F u) z := by
  rw [mass_eq_avg, avg_prod]
  apply Finset.expect_congr rfl
  intro u _
  rw [mass_eq_avg]

/-- The tail bound. If each of the independent events `E i` has probability
at most `ε`, then at least `τ` of them occur with probability at most
`(1 + (λ - 1) ε) ^ |I| / λ ^ τ`, for every `λ ≥ 1`. -/
theorem tail_bound {I : Type} {R : I → Type} [Fintype I] [∀ i, Fintype (R i)]
    [∀ i, Nonempty (R i)] (E : ∀ i, R i → Prop)
    {hE : ∀ i, DecidablePred (E i)} (ε lam : ℝ) (hlam : 1 ≤ lam) (τ : ℕ)
    (h : ∀ i, mass (fun r => decide (E i r)) true ≤ ε) :
    mass (fun ρ : (i : I) → R i => decide (τ ≤ (univ.filter fun i => E i (ρ i)).card)) true ≤
      (1 + (lam - 1) * ε) ^ Fintype.card I / lam ^ τ := by
  have hlam0 : 0 < lam := lt_of_lt_of_le one_pos hlam
  rw [mass_decide]
  have hprod : ∀ ρ : (i : I) → R i, ∏ i, (if E i (ρ i) then lam else 1) =
      lam ^ (univ.filter fun i => E i (ρ i)).card := by
    intro ρ
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  calc 𝔼 ρ : (i : I) → R i, (if τ ≤ (univ.filter fun i => E i (ρ i)).card then (1:ℝ) else 0)
      ≤ 𝔼 ρ : (i : I) → R i, (∏ i, (if E i (ρ i) then lam else 1)) / lam ^ τ := by
        apply Finset.expect_le_expect
        intro ρ _
        rw [hprod]
        split_ifs with hτ
        · rw [one_le_div (by positivity)]
          exact pow_le_pow_right₀ hlam hτ
        · positivity
    _ = (∏ i, 𝔼 r, (if E i r then lam else 1)) / lam ^ τ := by
        rw [← Finset.expect_div, avg_coord_product (K := R) (fun i r => if E i r then lam else 1)]
    _ ≤ (∏ _i : I, (1 + (lam - 1) * ε)) / lam ^ τ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply Finset.prod_le_prod
        · intro i _
          apply Finset.expect_nonneg
          intro r _
          split_ifs <;> positivity
        · intro i _
          rw [avg_ite]
          have hi := h i
          rw [mass_decide] at hi
          have := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hlam)
          linarith
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

end CDS.Compiler

end

end Part

/- Exact.Empirical -/
section Part

/-!
# A finite list for many bounded tests

Use both signs of each centered test. On a uniform random list the expected
sum of the exponential moments is at most the number of signed tests.
Choose a list whose sum is at most this bound. Each individual moment then
bounds the discrepancy of its test.
-/

namespace CDS.Compiler
open scoped BigOperators Classical
open Finset

private theorem exp_linear {x a : ℝ} (hx : |x| ≤ 1 / 2) (ha : 2 * x ^ 2 ≤ a) :
    Real.exp (x - a) ≤ 1 + x := by
  have hp : 0 < 1 + x := by linarith [(abs_le.mp hx).1]
  apply (Real.le_log_iff_exp_le hp).mp
  calc x - a ≤ x / (1 + x) := by
        rw [le_div_iff₀ hp]
        have ha0 : 0 ≤ a := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hx).1 ha0]
    _ = 1 - (1 + x)⁻¹ := by field_simp; ring
    _ ≤ Real.log (1 + x) := Real.one_sub_inv_le_log_of_pos hp

variable {T Z I : Type} [Fintype T] [Fintype Z] [Nonempty Z] [Fintype I]

private theorem exp_mean {W t a : ℝ} (ht : 0 < t) (hW : t * W ≤ 1 / 2)
    (ha : 2 * (t * W) ^ 2 ≤ a) (g : Z → ℝ) (hg : ∀ z, |g z| ≤ W)
    (hmean : (𝔼 z, g z) = 0) :
    (𝔼 L : I → Z, ∏ i, Real.exp (t * g (L i) - a)) ≤ 1 := by
  rw [avg_coord_product (K := fun _ : I => Z) (fun _ z => Real.exp (t * g z - a))]
  apply prod_le_one
  · intro i _
    exact expect_nonneg fun _ _ => (Real.exp_pos _).le
  intro i _
  calc (𝔼 z, Real.exp (t * g z - a)) ≤ 𝔼 z, (1 + t * g z) := by
        apply expect_le_expect
        intro z _
        have hb : |t * g z| ≤ t * W := by
          rw [abs_mul, abs_of_pos ht]
          exact mul_le_mul_of_nonneg_left (hg z) ht.le
        apply exp_linear (hb.trans hW)
        refine le_trans ?_ ha
        rw [← sq_abs (t * g z)]
        gcongr
    _ = 1 := by
        rw [expect_add_distrib, Fintype.expect_const, ← mul_expect, hmean, mul_zero, add_zero]

private theorem signed_list [Nonempty I] {d : ℕ} (hT : Fintype.card T ≤ 2 ^ d)
    {W t a ε : ℝ} (ht : 0 < t) (hW : t * W ≤ 1 / 2) (ha : 2 * (t * W) ^ 2 ≤ a)
    (hε : t * ε = 2 * a) (hsize : (d : ℝ) ≤ Fintype.card I * a) (g : T → Z → ℝ)
    (hg : ∀ j z, |g j z| ≤ W) (hmean : ∀ j, (𝔼 z, g j z) = 0) :
    ∃ L : I → Z, ∀ j, (𝔼 i, g j (L i)) ≤ ε := by
  let P (L : I → Z) (j : T) := ∏ i, Real.exp (t * g j (L i) - a)
  have hall : (𝔼 L, ∑ j, P L j) ≤ Fintype.card T := by
    rw [expect_sum_comm]
    calc (∑ j, 𝔼 L, P L j) ≤ ∑ _j : T, (1 : ℝ) :=
          sum_le_sum fun j _ => exp_mean ht hW ha (g j) (hg j) (hmean j)
      _ = Fintype.card T := by simp
  obtain ⟨L, _, hL⟩ := exists_le_of_expect_le univ_nonempty hall
  refine ⟨L, fun j => ?_⟩
  have hsum : ∑ i, (t * g j (L i) - a) ≤ (d : ℝ) := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_sum]
    calc P L j ≤ ∑ j', P L j' :=
          single_le_sum (f := P L) (fun j' _ => prod_nonneg fun _ _ => (Real.exp_pos _).le)
            (mem_univ j)
      _ ≤ Fintype.card T := hL
      _ ≤ (2 : ℝ) ^ d := by exact_mod_cast hT
      _ ≤ Real.exp 1 ^ d := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) d
      _ = Real.exp d := by rw [← Real.exp_nat_mul, mul_one]
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hsum
  apply le_of_mul_le_mul_left _ ht
  rw [hε, Fintype.expect_eq_sum_div_card, ← mul_div_assoc]
  have hi : (0 : ℝ) < Fintype.card I := by exact_mod_cast (Fintype.card_pos (α := I))
  rw [div_le_iff₀ hi]
  linarith

private theorem sample_size (d k : ℕ) :
    (d + 1) * (80000000000 * (2 ^ k) ^ 2) ≤ 2 ^ (2 * k + Nat.log 2 (d + 1) + 40) := by
  have h := (Nat.lt_pow_succ_log_self (b := 2) (by decide) (d + 1)).le
  calc (d + 1) * (80000000000 * (2 ^ k) ^ 2)
      ≤ (2 ^ (Nat.log 2 (d + 1) + 1)) * (2 ^ 39 * (2 ^ k) ^ 2) := by
        gcongr
        norm_num
    _ = 2 ^ (2 * k + Nat.log 2 (d + 1) + 40) := by ring

/-- A list with uniformly small error for all the tests. An index into the
list uses twice the logarithm of the range bound, plus the logarithm of
one more than the test description length and a constant. -/
theorem empirical {d k : ℕ} (hT : Fintype.card T ≤ 2 ^ d) (F : T → Z → ℝ)
    (hF : ∀ j z, 0 ≤ F j z ∧ F j z ≤ 2 ^ k) :
    ∃ L : Input (2 * k + Nat.log 2 (d + 1) + 40) → Z,
      ∀ j, |(𝔼 i, F j (L i)) - 𝔼 z, F j z| ≤ 1 / 100000 := by
  let W : ℝ := 2 ^ k
  let t := 1 / (400000 * W ^ 2)
  let a := 1 / (80000000000 * W ^ 2)
  let I := Input (2 * k + Nat.log 2 (d + 1) + 40)
  have hW : 1 ≤ W := one_le_pow₀ (by norm_num)
  have hW0 : 0 < W := by linarith
  have ht : 0 < t := by unfold t; positivity
  have htW : t * W ≤ 1 / 2 := by
    unfold t
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have ha : 2 * (t * W) ^ 2 ≤ a := by
    unfold t a
    refine le_of_eq ?_
    field_simp
    ring
  have hε : t * (1 / 100000) = 2 * a := by unfold t a; ring
  have hsize : ((d + 1 : ℕ) : ℝ) ≤ Fintype.card I * a := by
    unfold I a W
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_one_div,
      le_div_iff₀ (by positivity)]
    exact_mod_cast sample_size d k
  have hcount : Fintype.card (T × Bool) ≤ 2 ^ (d + 1) := by
    rw [Fintype.card_prod, Fintype.card_bool, pow_succ]
    exact Nat.mul_le_mul_right _ hT
  let avg (j : T) := 𝔼 z, F j z
  let g (j : T × Bool) (z : Z) := if j.2 then F j.1 z - avg j.1 else avg j.1 - F j.1 z
  have hg : ∀ j z, |g j z| ≤ W := by
    rintro ⟨j,b⟩ z
    have hl : 0 ≤ avg j := expect_nonneg fun w _ => (hF j w).1
    have hu : avg j ≤ W := by
      exact (expect_le_expect (g := fun _ => W) (s := univ)
        (fun w _ => (hF j w).2)).trans (Fintype.expect_const W).le
    have hz : F j z ≤ W := (hF j z).2
    cases b <;> simp only [g, Bool.false_eq_true, ↓reduceIte] <;> rw [abs_le] <;>
      constructor <;> linarith [(hF j z).1]
  have hmean : ∀ j, (𝔼 z, g j z) = 0 := by
    rintro ⟨j,b⟩
    cases b <;> simp only [g, Bool.false_eq_true, ↓reduceIte, expect_sub_distrib,
      Fintype.expect_const, avg, sub_self]
  obtain ⟨L, hL⟩ := signed_list hcount ht htW ha hε hsize g hg hmean
  refine ⟨L, fun j => abs_le.mpr ?_⟩
  have lo := hL (j,false)
  have hi := hL (j,true)
  simp only [g, Bool.false_eq_true, ↓reduceIte, expect_sub_distrib,
    Fintype.expect_const, avg] at lo hi
  exact ⟨by linarith, hi⟩

end CDS.Compiler

end Part

/- Exact.Observables -/
section Part

/-!
# Tests taking values in the unit interval

A bound on the change of expectation of every such test implies a total
variation bound. We use tests to measure the errors from rounding the
control probabilities and sampling on a public list.
-/

namespace CDS.Compiler
open scoped BigOperators Classical
open Finset

variable {T A I : Type} [Fintype T] [Fintype A] [Fintype I]

def UnitTest {S : Type} (h : S → ℝ) : Prop := ∀ s, 0 ≤ h s ∧ h s ≤ 1

theorem mean_bound [Nonempty A] {f : A → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) :
    (𝔼 a, f a) ≤ c := by
  exact (expect_le_expect (g := fun _ => c) (fun a _ => h a)).trans (Fintype.expect_const c).le

theorem mean_map (u : T → A) (h : A → ℝ) :
    (𝔼 t, h (u t)) = ∑ a, mass u a * h a := by
  simp_rw [mass_eq_avg, expect_mul]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro t _
  simp [ite_mul]

omit [Fintype A] in
theorem test_mean [Nonempty T] (u : T → A) {h : A → ℝ} (hh : UnitTest h) :
    0 ≤ (𝔼 t, h (u t)) ∧ (𝔼 t, h (u t)) ≤ 1 :=
  ⟨expect_nonneg fun _ _ => (hh _).1, mean_bound fun _ => (hh _).2⟩

theorem distance_of_tests (u v : T → A) {δ : ℝ}
    (h : ∀ g : A → ℝ, UnitTest g → (𝔼 t, g (u t)) - (𝔼 t, g (v t)) ≤ δ) :
    distance u v ≤ δ := by
  let g (a : A) : ℝ := if count v a ≤ count u a then 1 else 0
  have hg : UnitTest g := by intro a; unfold g; split <;> norm_num
  have eq (a : A) : (mass u a - mass v a) * g a =
      ((count u a - count v a : ℕ) : ℝ) / Nat.card T := by
    change ((count u a : ℝ) / Nat.card T - (count v a : ℝ) / Nat.card T) * _ = _
    by_cases ha : count v a ≤ count u a
    · simp [g, ha, Nat.cast_sub ha, sub_div]
    · simp [g, ha, Nat.sub_eq_zero_of_le (le_of_not_ge ha)]
  have he := h g hg
  rw [mean_map, mean_map, ← sum_sub_distrib] at he
  simp_rw [← sub_mul, eq] at he
  rw [← sum_div, ← Nat.cast_sum] at he
  rw [distance_eq_excess]
  exact he

theorem weighted_bound {p h : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hh : UnitTest h) : 0 ≤ ∑ a, p a * h a ∧ ∑ a, p a * h a ≤ 1 := by
  constructor
  · exact sum_nonneg fun a _ => mul_nonneg (hp a) (hh a).1
  · exact (sum_le_sum (fun a _ => mul_le_of_le_one_right (hp a) (hh a).2)).trans hp1.le

theorem weighted_change {p q h : A → ℝ} (hh : UnitTest h) :
    |(∑ a, p a * h a) - ∑ a, q a * h a| ≤ ∑ a, |p a - q a| := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (hh a).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hh a).2

/-- A sampler whose law has small total absolute error. -/
def Samples (u : T → A) (p : A → ℝ) (δ : ℝ) : Prop :=
  ∑ a, |mass u a - p a| ≤ δ

/-- A sampler that approximates the expectations against a density.
The density may be slightly unnormalized on the chosen list. -/
def Tests (u : T → A) (q : A → ℝ) (δ : ℝ) : Prop :=
  ∀ h : A → ℝ, UnitTest h → |(𝔼 t, h (u t)) - 𝔼 a, q a * h a| ≤ δ

/-- Two sampling errors add when the outer law is measured by total
absolute error and the inner sampler is measured by unit tests. -/
theorem mixture [Nonempty I] {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    {u : T → A} {δ ε : ℝ} (hu : Samples u p δ) {Z : Type} [Fintype Z]
    {v : A → I → Z} {q : A → Z → ℝ} (hv : ∀ a, Tests (v a) (q a) ε)
    (h : A → Z → ℝ) (hh : ∀ a, UnitTest (h a)) :
    |(𝔼 t : T × I, h (u t.1) (v (u t.1) t.2)) -
      ∑ a, p a * (𝔼 z, q a z * h a z)| ≤ δ + ε := by
  let w (a : A) := 𝔼 i, h a (v a i)
  have hw : UnitTest w := fun a => test_mean (v a) (hh a)
  rw [avg_prod, mean_map u w]
  refine (abs_sub_le _ (∑ a, p a * w a) _).trans (add_le_add
    ((weighted_change hw).trans hu) ?_)
  rw [← sum_sub_distrib]
  calc _ ≤ ∑ a, p a * ε := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (hp a)]
        exact mul_le_mul_of_nonneg_left (hv a (h a) (hh a)) (hp a)
    _ = ε := by rw [← sum_mul, hp1, one_mul]

end CDS.Compiler

end Part

/- Exact.Rounding -/
section Part

/-!
# Sampling with fair bits

Give every atom the integer part of its desired number of tickets. Any
remaining tickets can go to one fixed atom. The total deficit before
filling is at most the number of atoms. This also handles sampling from
a density whose average differs slightly from one.
-/

namespace CDS.Compiler
open scoped BigOperators Classical
open Finset

abbrev Tickets (n : ℕ) := Input n

theorem card_tickets (n : ℕ) : Fintype.card (Tickets n) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

variable {T A : Type} [Fintype T] [Nonempty T] [Fintype A]

private theorem round_law (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    ∃ u : T → A, Samples u p (2 * Fintype.card A / Nat.card T) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · simp at hp1
  let a₀ := Classical.choice hA
  let N := Nat.card T
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.card_pos (α := T))
  let m (a : A) := ⌊p a * N⌋₊
  have hm : ∑ a, m a ≤ N := by
    have hc : ∑ a, (m a : ℝ) ≤ N := by
      calc _ ≤ ∑ a, p a * N := sum_le_sum fun a _ => Nat.floor_le (mul_nonneg (hp a) hN.le)
        _ = N := by rw [← sum_mul, hp1, one_mul]
    exact_mod_cast hc
  let w (a : A) := m a + if a = a₀ then N - ∑ b, m b else 0
  have hw : ∑ a, w a = Nat.card T := by
    simpa [w, sum_add_distrib, N] using Nat.add_sub_of_le hm
  obtain ⟨u, hu⟩ := sample_counts (R := T) w hw
  have lower (a : A) : p a - 1 / N ≤ mass u a := by
    change p a - 1 / N ≤ (count u a : ℝ) / N
    rw [hu, le_div_iff₀ hN, sub_mul, one_div, inv_mul_cancel₀ hN.ne']
    have hfloor : p a * N < (m a : ℝ) + 1 := Nat.lt_floor_add_one _
    have hf : (m a : ℝ) ≤ w a := by exact_mod_cast (Nat.le_add_right (m a) _)
    linarith
  refine ⟨u, ?_⟩
  unfold Samples
  calc _ ≤ ∑ a, (mass u a - p a + 2 / N) := by
        apply sum_le_sum
        intro a _
        have hn : (0 : ℝ) ≤ 2 / N := by positivity
        have htwo : (2 : ℝ) / N = 2 * (1 / N) := by ring
        rw [abs_le]
        constructor <;> linarith [lower a]
    _ = 2 * Fintype.card A / Nat.card T := by
        rw [sum_add_distrib, sum_sub_distrib, sum_mass, hp1, sum_const, card_univ, nsmul_eq_mul]
        unfold N
        ring

/-- Twenty extra bits suffice for error at most `1 / 100000`. -/
theorem fair_sample {a : ℕ} (hA : Fintype.card A ≤ 2 ^ a) (p : A → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) :
    ∃ u : Tickets (a + 20) → A, Samples u p (1 / 100000) := by
  obtain ⟨u, hu⟩ := round_law (T := Tickets (a + 20)) p hp hp1
  unfold Samples at hu
  refine ⟨u, hu.trans ?_⟩
  have hc : (Fintype.card A : ℝ) ≤ 2 ^ a := by exact_mod_cast hA
  rw [Nat.card_eq_fintype_card, card_tickets, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card A)]

/-- On a nearly normalized list, normalization and rounding cost at most
`2 / 100000` against any test in the unit interval. -/
theorem fair_density {a : ℕ} (q : Tickets a → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hmean : |(𝔼 i, q i) - 1| ≤ 1 / 100000) :
    ∃ u : Tickets (a + 20) → Tickets a, Tests u q (2 / 100000) := by
  let S := ∑ i, q i
  have hS : 0 < S := by
    have hm : 0 < 𝔼 i, q i := by linarith [(abs_le.mp hmean).1]
    rw [Fintype.expect_eq_sum_div_card] at hm
    by_contra! hle
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hle (by positivity))) hm
  let p (i : Tickets a) := q i / S
  have hp (i : Tickets a) : 0 ≤ p i := div_nonneg (hq i) hS.le
  have hp1 : ∑ i, p i = 1 := by
    unfold p
    rw [← sum_div]
    exact div_self hS.ne'
  obtain ⟨u,hu⟩ := fair_sample (a := a) (card_tickets _).le p hp hp1
  refine ⟨u, ?_⟩
  intro h hh
  have hv := weighted_bound hp hp1 hh
  have hmul : (𝔼 i, q i * h i) = (𝔼 i, q i) * (∑ i, p i * h i) := by
    simp only [p, div_mul_eq_mul_div, Fintype.expect_eq_sum_div_card]
    rw [← sum_div]
    change _ = S * _ / _
    field_simp
  have hnorm : |(∑ i, p i * h i) - 𝔼 i, q i * h i| ≤ 1 / 100000 := by
    rw [hmul, ← one_sub_mul, abs_mul, abs_of_nonneg hv.1, abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv.2).trans hmean
  rw [mean_map]
  refine (abs_sub_le _ (∑ i, p i * h i) _).trans ?_
  exact (add_le_add ((weighted_change hh).trans hu) hnorm).trans (by norm_num)

end CDS.Compiler

end Part

/- Exact.Truncate -/
section Part

/-!
# Discarding rare controls

On the exceptional controls replace both densities by the uniform law. The
cost in the absolute difference of the two laws is at most twice the
discarded probability. The cost in correctness is at most that probability.
Locality survives because the discarded controls are independent of the
address, the mask and the secret.
-/

noncomputable section

namespace CDS.BaseData
open scoped BigOperators Classical
open Finset Compiler

variable {n b u D k : ℕ} {X K Z M : Type} {f : X → Input n → Bool}
  [Fintype K] [Fintype Z] [AddCommGroup Z] [Fintype M]
  (d : BaseData f K Z M b u D k)

def trunc (s : Bit) (θ : Bool) (i : K) (z : Z) :=
  if d.Tall i then 1 else d.E s θ i z

def loss (s : Bit) (z : Z) : ℝ := if d.h z = s then 0 else 1

def gap (z : Z) : ℝ :=
  ∑ i, d.p i * (d.trunc 0 false i z - d.trunc 1 false i z)

theorem loss_unit (s : Bit) : UnitTest (d.loss s) := by
  intro z
  unfold loss
  split <;> norm_num

theorem trunc_range (s : Bit) (θ : Bool) (i : K) (z : Z) :
    0 ≤ d.trunc s θ i z ∧ d.trunc s θ i z ≤ 2 ^ k := by
  unfold trunc
  split_ifs with h
  · exact ⟨zero_le_one, one_le_pow₀ (by norm_num)⟩
  · exact ⟨d.E_nonneg s θ i z, d.bounded s θ i h z⟩

theorem trunc_mean (s : Bit) (θ : Bool) (i : K) : (𝔼 z, d.trunc s θ i z) = 1 := by
  by_cases ht : d.Tall i
  · simp [trunc, ht]
  · simp only [trunc, ht, ↓reduceIte, d.E_mean]

theorem trunc_locality (x : X) (s : Bit) (i : K) (r : M) (z : Z) (y y' : Input n) :
    d.trunc s (f x y) i (z + d.shift x y (d.publish i y r)) =
      d.trunc s (f x y') i (z + d.shift x y' (d.publish i y' r)) := by
  unfold trunc
  rw [d.locality x s i r z y y']

theorem gap_bound (z : Z) : |d.gap z| ≤ (2 : ℝ) ^ k := by
  let w (s : Bit) := ∑ i, d.p i * d.trunc s false i z
  have hw (s : Bit) : 0 ≤ w s ∧ w s ≤ 2 ^ k := by
    constructor
    · exact sum_nonneg fun i _ => mul_nonneg (d.p_nonneg i) (d.trunc_range s false i z).1
    calc w s ≤ ∑ i, d.p i * 2 ^ k :=
          sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (d.trunc_range s false i z).2 (d.p_nonneg i)
      _ = 2 ^ k := by rw [← sum_mul, d.p_sum, one_mul]
  unfold gap
  simp_rw [mul_sub]
  rw [sum_sub_distrib]
  change |w 0 - w 1| ≤ _
  rw [abs_le]
  constructor <;> linarith [(hw 0).1, (hw 1).1, (hw 0).2, (hw 1).2]

theorem trunc_private : (𝔼 z, |d.gap z|) ≤ 12 / 10000 := by
  let g (z : Z) := ∑ i, d.p i * (d.E 0 false i z - d.E 1 false i z)
  let e (i : K) (z : Z) :=
    if d.Tall i then d.p i * (d.E 0 false i z + d.E 1 false i z) else 0
  have he (z : Z) : |d.gap z - g z| ≤ ∑ i, e i z := by
    unfold gap g
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    by_cases ht : d.Tall i
    · simp only [trunc, e, ht, ↓reduceIte, sub_self, mul_zero, zero_sub, abs_neg, abs_mul,
        abs_of_nonneg (d.p_nonneg i)]
      apply mul_le_mul_of_nonneg_left _ (d.p_nonneg i)
      rw [abs_le]
      constructor <;> linarith [d.E_nonneg 0 false i z, d.E_nonneg 1 false i z]
    · simp [trunc, e, ht]
  have hm (i : K) : (𝔼 z, e i z) = 2 * (if d.Tall i then d.p i else 0) := by
    by_cases ht : d.Tall i
    · simp only [e, ht, ↓reduceIte, ← mul_expect, expect_add_distrib, d.E_mean]
      ring
    · simp [e, ht]
  calc (𝔼 z, |d.gap z|) ≤ 𝔼 z, ((∑ i, e i z) + |g z|) := by
        apply expect_le_expect
        intro z _
        calc |d.gap z| = |d.gap z - g z + g z| := by rw [sub_add_cancel]
          _ ≤ |d.gap z - g z| + |g z| := abs_add_le _ _
          _ ≤ _ := add_le_add_left (he z) _
    _ = 2 * (∑ i, if d.Tall i then d.p i else 0) + 𝔼 z, |g z| := by
        rw [expect_add_distrib, expect_sum_comm]
        simp_rw [hm, ← mul_sum]
    _ ≤ 12 / 10000 := by
        have hp : (𝔼 z, |g z|) ≤ 1 / 1000 := d.privacy
        linarith [d.tall_mass]

theorem trunc_correct (s : Bit) :
    (∑ i, d.p i * (𝔼 z, d.trunc s true i z * d.loss s z)) ≤ 11 / 10000 := by
  have hcorrect : (∑ i, d.p i * (𝔼 z, d.E s true i z * d.loss s z)) ≤ 1 / 1000 :=
    d.correctness s
  calc _ ≤ ∑ i, (d.p i * (𝔼 z, d.E s true i z * d.loss s z) +
          (if d.Tall i then d.p i else 0)) := by
        apply sum_le_sum
        intro i _
        by_cases ht : d.Tall i
        · simp only [trunc, ht, ↓reduceIte, one_mul]
          have he : 0 ≤ 𝔼 z, d.E s true i z * d.loss s z :=
            expect_nonneg fun z _ => mul_nonneg (d.E_nonneg s true i z) (d.loss_unit s z).1
          have hl : (𝔼 z, d.loss s z) ≤ 1 := mean_bound fun z => (d.loss_unit s z).2
          exact (mul_le_of_le_one_right (d.p_nonneg i) hl).trans
            (le_add_of_nonneg_left (mul_nonneg (d.p_nonneg i) he))
        · simp [trunc, ht]
    _ ≤ 11 / 10000 := by
        rw [sum_add_distrib]
        linarith [d.tall_mass]

end CDS.BaseData

end

end Part

/- Exact.Tests -/
section Part

/-!
# The public list

The tests use only a control, a group shift and a constant number of bits.
The privacy test approximates the mean absolute difference of the two
densities after mixing over controls. The number of tests is independent of
the size of Alice's input space.
-/

noncomputable section

namespace CDS.BaseData
open scoped BigOperators Classical
open Finset Compiler

variable {n b u D k : ℕ} {X K Z M : Type} {f : X → Input n → Bool}
  [Fintype K] [Fintype Z] [AddCommGroup Z] [Fintype M]
  (d : BaseData f K Z M b u D k)

abbrev Label (u D k : ℕ) := Tickets (baseWidth u D k)

/-- Uniform estimates for every shift, including shifts determined by
different addresses and controls. -/
structure GoodList (L : Label u D k → Z) : Prop where
  normalized : ∀ s θ i v, |(𝔼 j, d.trunc s θ i (L j + v)) - 1| ≤ 1 / 100000
  correct : ∀ s i v,
    (𝔼 j, d.trunc s true i (L j + v) * d.loss s (L j + v)) ≤
      (𝔼 z, d.trunc s true i z * d.loss s z) + 1 / 100000
  private_bound : ∀ v, (𝔼 j, |d.gap (L j + v)|) ≤ 121 / 100000

private abbrev Test (K Z : Type) := (Bit × Bool × K × Z × Bool) ⊕ Z

private def observe (t : Test K Z) (z : Z) : ℝ :=
  match t with
  | .inl (s, θ, i, v, a) => d.trunc s θ i (z + v) * (if a then d.loss s (z + v) else 1)
  | .inr v => |d.gap (z + v)|

include d in
private theorem test_count : Fintype.card (Test K Z) ≤ 2 ^ (u + D + 10) := by
  simp only [Test, Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_bool]
  have hK := d.cardK
  have hZ := d.cardZ
  calc _ ≤ 2 * (2 * (2 ^ u * (2 ^ D * 2))) + 2 ^ D := by gcongr
    _ ≤ 2 ^ (u + D + 10) := by
        have h1 : 1 ≤ (2 : ℕ) ^ u := one_le_pow₀ (by decide)
        have h2 := Nat.mul_le_mul_right (2 ^ D) h1
        rw [pow_add, pow_add]
        norm_num
        nlinarith

private theorem test_range (t : Test K Z) (z : Z) :
    0 ≤ d.observe t z ∧ d.observe t z ≤ 2 ^ k := by
  rcases t with ⟨s, θ, i, v, a⟩ | v
  · have hb := d.trunc_range s θ i (z + v)
    cases a
    · simpa only [observe, Bool.false_eq_true, ↓reduceIte, mul_one] using hb
    · have hl := d.loss_unit s (z + v)
      exact ⟨mul_nonneg hb.1 hl.1, (mul_le_of_le_one_right hb.1 hl.2).trans hb.2⟩
  · exact ⟨abs_nonneg _, d.gap_bound (z + v)⟩

private theorem shift_mean (v : Z) (g : Z → ℝ) :
    (𝔼 z, g (z + v)) = 𝔼 z, g z :=
  Fintype.expect_equiv (Equiv.addRight v) _ _ fun _ => rfl

theorem good_list : ∃ L, d.GoodList L := by
  obtain ⟨L, hL⟩ := empirical d.test_count d.observe d.test_range
  refine ⟨L, ?_, ?_, ?_⟩
  · intro s θ i v
    have h := hL (.inl (s, θ, i, v, false))
    simp only [observe, Bool.false_eq_true, ↓reduceIte, mul_one] at h
    rw [shift_mean v (d.trunc s θ i), d.trunc_mean] at h
    exact h
  · intro s i v
    have h := (abs_le.mp (hL (.inl (s, true, i, v, true)))).2
    simp only [observe, ↓reduceIte] at h
    rw [shift_mean v (fun z => d.trunc s true i z * d.loss s z)] at h
    exact sub_le_iff_le_add'.mp h
  · intro v
    have h := (abs_le.mp (hL (.inr v))).2
    simp only [observe] at h
    rw [shift_mean v (fun z => |d.gap z|)] at h
    exact (sub_le_iff_le_add'.mp h).trans
      ((add_le_add_left d.trunc_private _).trans (by norm_num))

end CDS.BaseData

end

end Part

/- Exact.Sampler -/
section Part

/-!
# Sending an index into the public list

A fixed reference address suffices to define Alice's sampler. Locality
gives the same density at all other addresses. Fixing Bob's publication
determines the mask once the control is known and leaves both blocks
of fair sampling bits unchanged.
-/

noncomputable section

namespace CDS.BaseData
open scoped BigOperators Classical
open Finset Compiler

variable {n b u D k : ℕ} {X K Z M : Type} {f : X → Input n → Bool}
  [Fintype K] [Fintype Z] [AddCommGroup Z] [Fintype M]
  (d : BaseData f K Z M b u D k)

abbrev Coins (u D k : ℕ) := Tickets (u + 20) × Tickets (baseWidth u D k + 20)

/-- The list and the two deterministic samplers. -/
structure Plan where
  L : Label u D k → Z
  good : d.GoodList L
  control : Tickets (u + 20) → K
  control_close : Samples control d.p (1 / 100000)
  encode : X → Bit → K → M → Tickets (baseWidth u D k + 20) → Label u D k
  encode_close : ∀ x s i r y, Tests (encode x s i r)
    (fun j => d.trunc s (f x y) i (L j + d.shift x y (d.publish i y r))) (2 / 100000)

theorem plan_exists : Nonempty d.Plan := by
  obtain ⟨L, hL⟩ := d.good_list
  obtain ⟨control, hc⟩ := fair_sample d.cardK d.p d.p_nonneg d.p_sum
  let y₀ : Input n := fun _ => false
  have hex (x : X) (s : Bit) (i : K) (r : M) := fair_density
    (fun j => d.trunc s (f x y₀) i (L j + d.shift x y₀ (d.publish i y₀ r)))
    (fun _ => (d.trunc_range _ _ _ _).1)
    (hL.normalized s (f x y₀) i (d.shift x y₀ (d.publish i y₀ r)))
  choose encode he using hex
  refine ⟨⟨L, hL, control, hc, encode, ?_⟩⟩
  intro x s i r y
  simp_rw [d.trunc_locality x s i r _ y y₀]
  exact he x s i r

namespace Plan
variable {d} (P : d.Plan)

def protocol : Protocol X (Input n) (Coins u D k × M) (Label u D k) M where
  alice x s t := P.encode x s (P.control t.1.1) t.2 t.1.2
  bob y t := d.publish (P.control t.1.1) y t.2
  decode x y j m := d.h (P.L j + d.shift x y m)

/-- The two blocks of sampling bits remain uniform on every fiber. -/
def fiber (y : Input n) (m : M) : Coins u D k ≃ P.protocol.Fiber y m where
  toFun t := ⟨(t, (d.publish (P.control t.1) y).symm m), Equiv.apply_symm_apply _ _⟩
  invFun t := t.val.1
  left_inv := fun _ => rfl
  right_inv t := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact (Equiv.symm_apply_eq _).mpr t.property.symm

def selected (x : X) (s : Bit) (y : Input n) (m : M) (i : K) :=
  P.encode x s i ((d.publish i y).symm m)

/-- The shift used to decode at `y'` after conditioning at `y`.
It can depend on the control. -/
def offset (d : BaseData f K Z M b u D k) (x : X) (y : Input n) (m : M)
    (y' : Input n) (i : K) : Z :=
  d.shift x y' (d.publish i y' ((d.publish i y).symm m))

theorem test (x : X) (s : Bit) (y : Input n) (m : M) (y' : Input n)
    (g : K → Label u D k → ℝ) (hg : ∀ i, UnitTest (g i)) :
    |(𝔼 t : Coins u D k, g (P.control t.1) (P.selected x s y m (P.control t.1) t.2)) -
      ∑ i, d.p i * (𝔼 j, d.trunc s (f x y') i (P.L j + offset d x y m y' i) * g i j)| ≤
        3 / 100000 := by
  refine (mixture d.p_nonneg d.p_sum P.control_close
    (v := P.selected x s y m)
    (fun i => P.encode_close x s i ((d.publish i y).symm m) y') g hg).trans ?_
  norm_num

end Plan
end CDS.BaseData

end

end Part

/- Exact.Accuracy -/
section Part

/-!
# Error bounds for the index into the public list

On a true address we apply the empirical test at a shift that can vary
with the control. On a false address, conditioning fixes the shift. We
then bound the expectation of any test on Alice's index by the empirical
mean of the absolute difference of the two mixed densities.
-/

namespace CDS.BaseData.Plan
open scoped BigOperators Classical
open Finset Compiler

variable {n b u D k : ℕ} {X K Z M : Type} {f : X → Input n → Bool}
  [Fintype K] [Fintype Z] [AddCommGroup Z] [Fintype M]
  {d : BaseData f K Z M b u D k} (P : d.Plan)

private theorem list_correct (s : Bit) (v : K → Z) :
    (∑ i, d.p i * (𝔼 j, d.trunc s true i (P.L j + v i) * d.loss s (P.L j + v i))) ≤
      111 / 100000 := by
  calc _ ≤ ∑ i, d.p i * ((𝔼 z, d.trunc s true i z * d.loss s z) + 1 / 100000) :=
          sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (P.good.correct s i (v i)) (d.p_nonneg i)
    _ ≤ 111 / 100000 := by
        simp_rw [mul_add, sum_add_distrib, ← sum_mul, d.p_sum]
        linarith [d.trunc_correct s]

private theorem list_private (v : Z) (g : Label u D k → ℝ) (hg : UnitTest g) :
    (∑ i, d.p i * (𝔼 j, d.trunc 0 false i (P.L j + v) * g j)) -
      (∑ i, d.p i * (𝔼 j, d.trunc 1 false i (P.L j + v) * g j)) ≤ 121 / 100000 := by
  simp_rw [mul_expect]
  rw [← expect_sum_comm, ← expect_sum_comm, ← expect_sub_distrib]
  refine le_trans (expect_le_expect ?_) (P.good.private_bound v)
  intro j _
  rw [← sum_sub_distrib]
  calc _ = d.gap (P.L j + v) * g j := by
        unfold gap
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        ring
    _ ≤ |d.gap (P.L j + v)| * g j :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (hg j).1
    _ ≤ |d.gap (P.L j + v)| := mul_le_of_le_one_right (abs_nonneg _) (hg j).2

/-- The referee decodes at `y'`, even though the fiber is taken at `y`. -/
theorem correct (x : X) (y : Input n) (m : M) (y' : Input n) (hxy : f x y' = true) (s : Bit) :
    mass (fun r : P.protocol.Fiber y m =>
      decide (P.protocol.decode x y' (P.protocol.alice x s r.val)
        (P.protocol.bob y' r.val) ≠ s)) true ≤ 1 / 100 := by
  let v := offset d x y m y'
  let g (i : K) (j : Label u D k) := d.loss s (P.L j + v i)
  have hg (i : K) : UnitTest (g i) := fun j => d.loss_unit s _
  have ht := (abs_le.mp (P.test x s y m y' g hg)).2
  rw [hxy] at ht
  rw [← mass_reindex (P.fiber y m), mass_decide]
  calc _ = 𝔼 t : Coins u D k, g (P.control t.1) (P.selected x s y m (P.control t.1) t.2) := by
        apply expect_congr rfl
        intro t _
        let a := d.h (P.L (P.selected x s y m (P.control t.1) t.2) + v (P.control t.1))
        change (if a ≠ s then (1 : ℝ) else 0) = (if a = s then 0 else 1)
        by_cases ha : a = s <;> simp [ha]
    _ ≤ 1 / 100 := by
        have h := P.list_correct s v
        unfold g v at ht
        unfold v at h
        linarith only [ht, h]

/-- At the address defining the fiber all controls give the same shift. -/
theorem private_cell (x : X) (y : Input n) (m : M) (hxy : f x y = false) :
    distance (fun r : P.protocol.Fiber y m => P.protocol.alice x 0 r.val)
      (fun r : P.protocol.Fiber y m => P.protocol.alice x 1 r.val) ≤ 1 / 100 := by
  rw [← distance_reindex (P.fiber y m)]
  apply distance_of_tests
  intro g hg
  have ht (s : Bit) := P.test x s y m y (fun _ => g) (fun _ => hg)
  simp only [offset, Equiv.apply_symm_apply, hxy] at ht
  change (𝔼 t : Coins u D k, g (P.selected x 0 y m (P.control t.1) t.2)) -
    (𝔼 t : Coins u D k, g (P.selected x 1 y m (P.control t.1) t.2)) ≤ _
  linarith only [(abs_le.mp (ht 0)).2, (abs_le.mp (ht 1)).1, P.list_private (d.shift x y m) g hg]

theorem errors : P.protocol.ConditionalErrors f (1 / 100) :=
  ⟨P.correct, P.private_cell⟩

end CDS.BaseData.Plan

end Part

/- Exact.Base -/
section Part

/-!
# Bounded-error disclosure from the finite data

Alice sends an index into a fixed list. Bob sends a permuted mask.
The random tape consists of the mask, a block for sampling a control
and a block for sampling the index.
-/

namespace CDS.BaseData
open Compiler

variable {n b u D k : ℕ} {X K Z M : Type} {f : X → Input n → Bool}
  [Fintype K] [Fintype Z] [AddCommGroup Z] [Fintype M]

theorem Plan.bits {d : BaseData f K Z M b u D k} (P : d.Plan) :
    P.protocol.Bits (b + u + baseWidth u D k + 40) (baseWidth u D k) b := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    simp only [Coins, Fintype.card_prod, card_tickets, d.cardM]
    ring
  · rw [Nat.card_eq_fintype_card]
    exact (card_tickets _).le
  · rw [Nat.card_eq_fintype_card]
    exact d.cardM.le

/-- The construction has both conditional errors at most `1 / 100`.
Alice uses `2 k + ⌊log₂(u + D + 11)⌋ + 40` bits. -/
theorem build (d : BaseData f K Z M b u D k) :
    ∃ (R A B : Type) (_ : Fintype A) (_ : Fintype B)
      (p : Protocol X (Input n) R A B),
      p.ConditionalErrors f (1 / 100) ∧
        p.Bits (b + u + baseWidth u D k + 40) (baseWidth u D k) b := by
  obtain ⟨P⟩ := d.plan_exists
  exact ⟨_, _, _, inferInstance, inferInstance, P.protocol, P.errors, P.bits⟩

end CDS.BaseData

end Part

/- Bridge.Encode -/
section Part

/-!
# Encoding conditional protocols on bit strings

For a valid Bob label the tape bijection restricts to a bijection of
fibers. Alice's labels are postprocessed by an injection. Invalid labels
have empty fibers, for which both conditional errors are zero.
-/

noncomputable section
namespace Bridge
open CDS CDS.Compiler
open scoped Classical

variable {X R A B : Type} {n r a b : ℕ} (e : Encoding R A B r a b)
  (p : Protocol X (Input n) R A B)

def encodeFiber (y : Input n) (w : B) : (e.encode p).Fiber y (e.right w) ≃ p.Fiber y w :=
  e.tape.subtypeEquiv (fun _ => e.right.injective.eq_iff)

theorem emptyFiber (y : Input n) {w : Input b} (hw : ¬∃ v, e.right v = w) :
    IsEmpty ((e.encode p).Fiber y w) :=
  ⟨fun u => hw ⟨p.bob y (e.tape u.val),u.property⟩⟩

private theorem reindex {R T O : Type} (a : T ≃ R) (g : R → O) (v : O) :
    mass (fun u => g (a u)) v = mass g v := by
  unfold mass
  rw [Nat.card_congr a, Nat.card_congr (a.subtypeEquiv (p := fun u => g (a u) = v)
    (q := fun w => g w = v) (fun _ => Iff.rfl))]

variable {p} {f : X → Input n → Bool}

theorem encoding_conditional [Fintype A] {ε : ℝ} (he : 0 ≤ ε)
    (h : p.ConditionalErrors f ε) : (e.encode p).ConditionalErrors f ε := by
  constructor
  · intro x y w y' hxy s
    by_cases hw : ∃ v, e.right v = w
    · obtain ⟨v,rfl⟩ := hw
      simp only [Encoding.decode]
      exact (reindex (encodeFiber e p y v) (fun u =>
        decide (p.decode x y' (p.alice x s u.val) (p.bob y' u.val) ≠ s)) true).trans_le
        (h.1 x y v y' hxy s)
    · have := emptyFiber e p y hw
      simpa [mass, Nat.card] using he
  intro x y w hxy
  by_cases hw : ∃ v, e.right v = w
  · obtain ⟨v,rfl⟩ := hw
    let a := encodeFiber e p y v
    let g (s : ZMod 2) (u : p.Fiber y v) := p.alice x s u.val
    refine le_trans (distance_map e.left (fun u => g 0 (a u)) (fun u => g 1 (a u))) ?_
    simp only [distance, reindex]
    exact h.2 x y v hxy
  · have := emptyFiber e p y hw
    simpa [distance, mass, Nat.card] using he

theorem bit_protocol {K Z M : Type} [Fintype K] [Fintype Z] [AddCommGroup Z] [Fintype M]
    {u D k : ℕ} (data : BaseData f K Z M b u D k) :
    ∃ p : BitProtocol X n (b + u + baseWidth u D k + 40) (baseWidth u D k) b,
      p.ConditionalErrors f (1 / 100) := by
  obtain ⟨R,A,B,hA,hB,q,hq,hw⟩ := data.build
  obtain ⟨e⟩ := hw.encoding
  exact ⟨e.encode q, encoding_conditional e (by norm_num) hq⟩

end Bridge

end

end Part

/- Retrieval.Atoms -/
section Part

/-! # Products using each row at most once

Each row holds a vector over a field of characteristic two. Its elementary observations are
Frobenius powers of individual entries. They are additive and squaring one of them gives
another elementary observation. We keep track of the permitted observations at each row to
control overlapping products.
-/

namespace Retrieval

open Finset

theorem bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

abbrev Grid (J I K : Type) := J → I → K
abbrev Atom (I : Type) (l : ℕ) := I × Fin l

variable {J I K : Type} {l : ℕ} [Field K]

def readAtom (a : Atom I l) (x : I → K) : K := x a.1 ^ (2 ^ a.2.val)

theorem readAtom_add [CharP K 2] (a : Atom I l) (x y : I → K) :
    readAtom a (x + y) = readAtom a x + readAtom a y :=
  add_pow_expChar_pow _ _ 2 _

@[simp] theorem readAtom_zero (a : Atom I l) : readAtom a (0 : I → K) = 0 :=
  zero_pow (by positivity)

def half (h : Fin l) : Fin l :=
  if hp : h.val = 0 then ⟨l - 1, by have := h.isLt; omega⟩ else ⟨h.val - 1, by omega⟩

def twice (h : Fin l) : Fin l :=
  if hp : h.val + 1 < l then ⟨h.val + 1, hp⟩ else ⟨0, by have := h.isLt; omega⟩

@[simp] theorem twice_half (h : Fin l) : twice (half h) = h := by
  apply Fin.ext
  by_cases hh : h.val = 0
  · have hs : ¬ l - 1 + 1 < l := by omega
    simp [half, twice, hh, hs]
  · have hs : h.val - 1 + 1 < l := by omega
    simp only [twice, half, dif_neg hh, dif_pos hs]
    omega

def rootAtom (a : Atom I l) : Atom I l := (a.1, half a.2)

theorem readAtom_sq (cycle : ∀ x : K, x ^ (2 ^ l) = x) (a : Atom I l) (x : I → K) :
    readAtom a x * readAtom a x = readAtom (a.1, twice a.2) x := by
  unfold readAtom
  rw [← sq, ← pow_mul, ← pow_succ]
  by_cases h : a.2.val + 1 < l
  · simp [twice, h]
  · have h' : a.2.val + 1 = l := by omega
    rw [h', cycle]
    simp [twice, h]

theorem readAtom_root_sq (cycle : ∀ x : K, x ^ (2 ^ l) = x) (a : Atom I l) (x : I → K) :
    readAtom (rootAtom a) x * readAtom (rootAtom a) x = readAtom a x := by
  rw [readAtom_sq cycle]
  simp [rootAtom]

def rowMon (U : Finset J) (a : J → Atom I l) (X : Grid J I K) : K :=
  ∏ j ∈ U, readAtom (a j) (X j)

/-- An allowed polynomial is a linear combination of products of permitted observations,
using each row at most once. -/
def Rows (K : Type) [Field K] (S : Finset J) (allow : J → Atom I l → Prop) :
    Submodule K (Grid J I K → K) :=
  Submodule.span K {f | ∃ U ⊆ S, ∃ a : J → Atom I l,
    (∀ j ∈ U, allow j (a j)) ∧ f = rowMon U a}

abbrev Free (K I : Type) [Field K] (l : ℕ) (S : Finset J) :=
  Rows K S (fun _ (_ : Atom I l) => True)

def pins [DecidableEq J] (D : Finset J) (a : J → Atom I l) (j : J) (b : Atom I l) :
    Prop := j ∈ D → b = a j

theorem rowMon_mem {S U : Finset J} {allow : J → Atom I l → Prop} (hu : U ⊆ S)
    (a : J → Atom I l) (ha : ∀ j ∈ U, allow j (a j)) :
    rowMon U a ∈ Rows K S allow :=
  Submodule.subset_span ⟨U, hu, a, ha, rfl⟩

theorem Rows.weaken {S T : Finset J} {p q : J → Atom I l → Prop}
    (hst : S ⊆ T) (hp : ∀ j ∈ S, ∀ b, p j b → q j b) :
    Rows K S p ≤ Rows K T q := by
  refine Submodule.span_le.mpr ?_
  rintro f ⟨U, hu, a, ha, rfl⟩
  exact rowMon_mem (hu.trans hst) a fun j hj => hp j (hu hj) _ (ha j hj)

theorem Free.mono {S T : Finset J} (hst : S ⊆ T) :
    Free K I l S ≤ Free K I l T :=
  Rows.weaken hst fun _ _ _ _ => trivial

theorem Rows.const [Nonempty I] [NeZero l] {S : Finset J} {allow : J → Atom I l → Prop}
    (c : K) : (fun _ => c) ∈ Rows K S allow := by
  let a : J → Atom I l := fun _ => (Classical.arbitrary I, 0)
  have h := (Rows K S allow).smul_mem c (rowMon_mem (empty_subset S) a (by simp))
  simpa [rowMon, Pi.smul_def] using h

theorem Rows.atom {S : Finset J} {allow : J → Atom I l → Prop}
    {j : J} (hj : j ∈ S) (b : Atom I l) (hb : allow j b) :
    (fun X => readAtom b (X j)) ∈ Rows K S allow := by
  have h : (fun X : Grid J I K => readAtom b (X j)) = rowMon {j} (fun _ => b) := by
    funext X
    simp [rowMon]
  rw [h]
  exact rowMon_mem (singleton_subset_iff.mpr hj) _ (by simpa using hb)

theorem Free.entry [NeZero l] {S : Finset J} {j : J} (hj : j ∈ S) (i : I) :
    (fun X => X j i) ∈ Free K I l S := by
  simpa [readAtom] using (Rows.atom (K := K) (allow := fun _ _ => True) hj
    (i, (0 : Fin l)) trivial)

variable [DecidableEq J]

/-- At each row common to two monomials the factors must coincide. Their product is
a single Frobenius power again. -/
theorem rowMon_mul {U V : Finset J} (a b : J → Atom I l)
    (h : ∀ j ∈ U, j ∈ V → (∀ x : K, x ^ (2 ^ l) = x) ∧ a j = b j) :
    (rowMon U a * rowMon V b : Grid J I K → K) =
      rowMon (U ∪ V) (fun j => if j ∈ U then
        if j ∈ V then ((a j).1, twice (a j).2) else a j else b j) := by
  funext X
  have extprod (s t : Finset J) (hs : s ⊆ t) (f : J → K) :
      ∏ j ∈ s, f j = ∏ j ∈ t, if j ∈ s then f j else 1 := by
    rw [← prod_filter]
    congr 1
    ext j
    simp only [mem_filter]
    exact ⟨fun hj => ⟨hs hj, hj⟩, And.right⟩
  rw [Pi.mul_apply, rowMon, rowMon, rowMon,
    extprod U (U ∪ V) subset_union_left, extprod V (U ∪ V) subset_union_right,
    ← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  by_cases hu : j ∈ U
  · by_cases hv : j ∈ V
    · obtain ⟨cycle, he⟩ := h j hu hv
      simp [hu, hv, ← he, readAtom_sq cycle]
    · simp [hu, hv]
  · have hv := (mem_union.mp hj).resolve_left hu
    simp [hu, hv]

theorem Rows.mul {S T : Finset J} {p q r : J → Atom I l → Prop}
    {P Q : Grid J I K → K} (hP : P ∈ Rows K S p) (hQ : Q ∈ Rows K T q)
    (hp : ∀ j ∈ S, ∀ b, p j b → r j b)
    (hq : ∀ j ∈ T, ∀ b, q j b → r j b)
    (hc : ∀ j ∈ S, j ∈ T → ∀ a b, p j a → q j b →
      (∀ x : K, x ^ (2 ^ l) = x) ∧ a = b ∧ r j (a.1, twice a.2)) :
    P * Q ∈ Rows K (S ∪ T) r := by
  induction hP, hQ using Submodule.span_induction₂ with
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ =>
      rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ =>
      rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
  | smul_left c _ _ _ _ h =>
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  | smul_right c _ _ _ _ h =>
      rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | mem_mem P Q hP hQ =>
      obtain ⟨U, hu, a, ha, rfl⟩ := hP
      obtain ⟨V, hv, b, hb, rfl⟩ := hQ
      have cc := fun j hj hj' => hc j (hu (x := j) hj) (hv hj') _ _ (ha j hj) (hb j hj')
      rw [rowMon_mul _ _ (fun j hj hj' => ⟨(cc j hj hj').1, (cc j hj hj').2.1⟩)]
      refine rowMon_mem (union_subset_union hu hv) _ fun j hj => ?_
      by_cases hju : j ∈ U
      · by_cases hjv : j ∈ V
        · simpa [hju, hjv] using (cc j hju hjv).2.2
        · simpa [hju, hjv] using hp j (hu hju) _ (ha j hju)
      · have hjv := (mem_union.mp hj).resolve_left hju
        simpa [hju] using hq j (hv hjv) _ (hb j hjv)

theorem Rows.disjoint_mul {S T : Finset J} {r : J → Atom I l → Prop}
    {P Q : Grid J I K → K} (hP : P ∈ Rows K S r) (hQ : Q ∈ Rows K T r)
    (h : Disjoint S T) : P * Q ∈ Rows K (S ∪ T) r :=
  Rows.mul hP hQ (fun _ _ _ hb => hb) (fun _ _ _ hb => hb)
    fun _ hj hj' => (disjoint_left.mp h hj hj').elim

end Retrieval

end Part

/- Retrieval.Difference -/
section Part

/-! # Finite differences on sets of rows

Alternating signs disappear in characteristic two. The difference on a set of rows of a
product using each row at most once factors into the designated error entries and a function
of the clean word.
-/

namespace Retrieval

open Finset

variable {J I K : Type} {l : ℕ} [Field K] [DecidableEq J]

def keep (E : Grid J I K) (U : Finset J) : Grid J I K :=
  fun j => if j ∈ U then E j else 0

def diff (P : Grid J I K → K) (D : Finset J) (X E : Grid J I K) : K :=
  ∑ U ∈ D.powerset, P (X + keep E U)

@[simp] theorem keep_empty (E : Grid J I K) : keep E ∅ = 0 := by
  ext j
  simp [keep]

@[simp] theorem diff_empty (P : Grid J I K → K) (X E : Grid J I K) :
    diff P ∅ X E = P X := by
  simp [diff]

theorem diff_add (P Q : Grid J I K → K) (D : Finset J) (X E : Grid J I K) :
    diff (P + Q) D X E = diff P D X E + diff Q D X E := by
  simp [diff, sum_add_distrib]

theorem diff_smul (c : K) (P : Grid J I K → K) (D : Finset J) (X E : Grid J I K) :
    diff (c • P) D X E = c * diff P D X E := by
  simp [diff, mul_sum]

omit [DecidableEq J] in
theorem Rows.depends {S : Finset J} {p : J → Atom I l → Prop}
    {P : Grid J I K → K} (hP : P ∈ Rows K S p)
    {X Y : Grid J I K} (h : ∀ j ∈ S, X j = Y j) : P X = P Y := by
  induction hP using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨U, hu, a, _, rfl⟩ := hf
      exact prod_congr rfl fun j hj => by rw [h j (hu hj)]
  | zero => rfl
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul _ _ _ ha => simp [ha]

theorem rowMon_mul_prod [CharP K 2] (U : Finset J) (a : J → Atom I l) (X E : Grid J I K) :
    rowMon U a (E + X) =
      ∑ D ∈ U.powerset, rowMon D a E * rowMon (U \ D) a X := by
  simp only [rowMon, Pi.add_apply, readAtom_add, prod_add]

variable [CharP K 2]

theorem sum_powerset_twice (g : Finset J → K) (D : Finset J) :
    ∑ S ∈ D.powerset, ∑ T ∈ S.powerset, g T = g D := by
  induction D using Finset.induction_on generalizing g with
  | empty => simp
  | insert j D hj ih =>
    have h : ∀ S ∈ D.powerset,
        ∑ T ∈ (insert j S).powerset, g T =
        ∑ T ∈ S.powerset, g T + ∑ T ∈ S.powerset, g (insert j T) :=
      fun S hs => sum_powerset_insert (fun h => hj (mem_powerset.mp hs h)) g
    rw [sum_powerset_insert hj, sum_congr rfl h, sum_add_distrib, ih g,
      ih (fun T => g (insert j T)), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

theorem diff_rowMon (U : Finset J) (a : J → Atom I l) (D : Finset J)
    (X E : Grid J I K) :
    diff (rowMon U a) D X E =
      if D ⊆ U then rowMon D a E * rowMon (U \ D) a X else 0 := by
  let g (L : Finset J) := if L ⊆ U then rowMon L a E * rowMon (U \ L) a X else 0
  have he (S : Finset J) :
      rowMon U a (X + keep E S) = ∑ L ∈ S.powerset, g L := by
    rw [add_comm, rowMon_mul_prod]
    let q (L : Finset J) := rowMon L a (keep E S) * rowMon (U \ L) a X
    have hg : ∑ L ∈ (S ∩ U).powerset, g L = ∑ L ∈ S.powerset, g L := by
      refine sum_subset (powerset_mono.mpr inter_subset_left) fun L hL h' => ?_
      have hn : ¬ L ⊆ U := fun h =>
        h' (mem_powerset.mpr (subset_inter (mem_powerset.mp hL) h))
      simp [g, hn]
    have hq : ∑ L ∈ (S ∩ U).powerset, q L = ∑ L ∈ U.powerset, q L := by
      refine sum_subset (powerset_mono.mpr inter_subset_right) fun L hL h' => ?_
      have hn : ¬ L ⊆ S := fun h =>
        h' (mem_powerset.mpr (subset_inter h (mem_powerset.mp hL)))
      obtain ⟨i, hi, hi'⟩ := not_subset.mp hn
      unfold q rowMon
      rw [prod_eq_zero hi (by simp [keep, hi']), zero_mul]
    refine hq.symm.trans (Eq.trans ?_ hg)
    refine sum_congr rfl fun L hL => ?_
    have hs := mem_powerset.mp hL
    unfold q g
    rw [if_pos (hs.trans inter_subset_right)]
    congr 1
    exact prod_congr rfl fun i hi => by simp [keep, (hs.trans inter_subset_left) hi]
  exact (sum_congr rfl (fun S _ => he S)).trans (sum_powerset_twice g D)

theorem sum_powerset_const_zero {D : Finset J} (hD : D.Nonempty) (x : K) :
    ∑ _ ∈ D.powerset, x = 0 := by
  obtain ⟨j, hj⟩ := hD
  rw [← insert_erase hj, sum_powerset_insert (notMem_erase j D), CharTwo.add_self_eq_zero]

theorem diff_of_agreement (P : Grid J I K → K) (X E : Grid J I K)
    {D : Finset J} (hD : D.Nonempty) (c : K)
    (h : ∀ L ⊂ D, P (X + keep E L) = c) :
    diff P D X E = P (X + keep E D) + c := by
  let f (L : Finset J) := P (X + keep E L)
  have he : ∑ L ∈ D.powerset, f L + ∑ _ ∈ D.powerset, c =
      P (X + keep E D) + c := by
    rw [← sum_add_distrib, sum_eq_single_of_mem D (mem_powerset.mpr (Subset.refl D))]
    · intro L hL hne
      unfold f
      rw [h L (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hL, hne⟩),
        CharTwo.add_self_eq_zero]
  rw [sum_powerset_const_zero hD, add_zero] at he
  exact he

end Retrieval

end Part

/- Retrieval.Agreement -/
section Part

/-! # Clean recovery and error detection

A linear combination of row products can recover a function of the hidden coefficients in
the presence of errors. The two ingredients are recovery without errors and a detector for
a prescribed set of erroneous rows.
-/

namespace Retrieval

open Finset

variable {Γ J I K : Type} {l : ℕ} [Field K] [DecidableEq J]

/-- At most k of the available rows may have errors. -/
def Agrees (C : Γ → Grid J I K) (S : Finset J) (k : ℕ)
    (g : Γ → K) (P : Grid J I K → K) : Prop :=
  ∀ γ E L, L ⊆ S → L.card ≤ k → P (C γ + keep E L) = g γ

/-- All functions with a single interpolant that works at every error pattern of size at
most k. -/
def Recover (l : ℕ) (C : Γ → Grid J I K) (S : Finset J) (k : ℕ) :
    Submodule K (Γ → K) where
  carrier := {g | ∃ P ∈ Free K I l S, Agrees C S k g P}
  zero_mem' := ⟨0, Submodule.zero_mem _, by intro _ _ _ _ _; rfl⟩
  add_mem' := by
    rintro g h ⟨P, hp, hp'⟩ ⟨Q, hq, hq'⟩
    exact ⟨P + Q, Submodule.add_mem _ hp hq, fun γ E L hL hk => by
      simp only [Pi.add_apply, hp' γ E L hL hk, hq' γ E L hL hk]⟩
  smul_mem' := by
    rintro c g ⟨P, hp, hp'⟩
    exact ⟨c • P, Submodule.smul_mem _ c hp, fun γ E L hL hk => by
      simp only [Pi.smul_apply, hp' γ E L hL hk]⟩

/-- Every function of the hidden data can be read from d clean rows. -/
def Clean (l : ℕ) (C : Γ → Grid J I K) (d : ℕ) : Prop :=
  ∀ (T : Finset J), d ≤ T.card → ∀ g : Γ → K,
    ∃ P ∈ Free K I l T, ∀ γ, P (C γ) = g γ

/-- A detector for D uses rows in U. It reads a prescribed product of errors on D,
requires at least that many errors on U to be nonzero, and respects the atom restriction
on D when expanded in the observed entries. -/
structure Detector (C : Γ → Grid J I K) (D U : Finset J) (a : J → Atom I l)
    (P : Grid J I K → K) : Prop where
  sub : D ⊆ U
  mem : P ∈ Rows K U (pins D a)
  exactOn : ∀ γ E, P (C γ + keep E D) = rowMon D a E
  weight : ∀ γ E L, P (C γ + keep E L) ≠ 0 → D.card ≤ (L ∩ U).card

/-- The extra cost of a detector beyond two positions per prescribed error is at most b. -/
def Detects (l : ℕ) (C : Γ → Grid J I K) (b : ℕ) : Prop :=
  ∀ (S D : Finset J), D ⊆ S → 2 * D.card + b ≤ S.card → ∀ a : J → Atom I l,
    ∃ U ⊆ S, U.card ≤ 2 * D.card + b ∧ ∃ P, Detector C D U a P

namespace Detector

theorem empty (C : Γ → Grid J I K) (a : J → Atom I l) :
    Detector C ∅ ∅ a (rowMon ∅ a) := by
  refine ⟨Subset.refl _, rowMon_mem (Subset.refl _) a ?_, ?_, ?_⟩
  · simp
  · simp [rowMon]
  · simp

theorem restrict {C : Γ → Grid J I K} {D U : Finset J} {a : J → Atom I l}
    {P : Grid J I K → K} (hP : Detector C D U a P)
    (γ : Γ) (E : Grid J I K) {L : Finset J} (h : L ∩ U = D) :
    P (C γ + keep E L) = rowMon D a E := by
  rw [← hP.exactOn γ E]
  refine Rows.depends hP.mem fun j hj => ?_
  have he : j ∈ L ↔ j ∈ D := by rw [← h]; simp [hj]
  simp [keep, he]

theorem union {C : Γ → Grid J I K} {D D' U U' : Finset J} {a : J → Atom I l}
    {P Q : Grid J I K → K} (hP : Detector C D U a P) (hQ : Detector C D' U' a Q)
    (h : Disjoint U U') : Detector C (D ∪ D') (U ∪ U') a (P * Q) := by
  have hd := h.mono hP.sub hQ.sub
  refine ⟨union_subset_union hP.sub hQ.sub, ?_, ?_, ?_⟩
  · refine Rows.disjoint_mul ?_ ?_ h
    · refine Rows.weaken (Subset.refl _) ?_ hP.mem
      intro j hj b hb ht
      exact hb ((mem_union.mp ht).resolve_right (fun hj' =>
        disjoint_left.mp h hj (hQ.sub hj')))
    · refine Rows.weaken (Subset.refl _) ?_ hQ.mem
      intro j hj b hb ht
      exact hb ((mem_union.mp ht).resolve_left (fun hj' =>
        disjoint_left.mp h (hP.sub hj') hj))
  · intro γ E
    have hu : (D ∪ D') ∩ U = D := by
      ext j
      simp only [mem_inter, mem_union]
      exact ⟨fun h₀ => h₀.1.resolve_right (fun hj' =>
        disjoint_left.mp h h₀.2 (hQ.sub hj')), fun hj => ⟨Or.inl hj, hP.sub hj⟩⟩
    have hu' : (D ∪ D') ∩ U' = D' := by
      ext j
      simp only [mem_inter, mem_union]
      exact ⟨fun h₀ => h₀.1.resolve_left (fun hj' =>
        disjoint_left.mp h (hP.sub hj') h₀.2), fun hj => ⟨Or.inr hj, hQ.sub hj⟩⟩
    rw [Pi.mul_apply, hP.restrict γ E hu, hQ.restrict γ E hu', rowMon, rowMon, rowMon,
      prod_union hd]
  · intro γ E L hn
    simp only [Pi.mul_apply, ne_eq, mul_eq_zero, not_or] at hn
    rw [card_union_of_disjoint hd, inter_union_distrib_left,
      card_union_of_disjoint (h.mono inter_subset_right inter_subset_right)]
    exact Nat.add_le_add (hP.weight γ E L hn.1) (hQ.weight γ E L hn.2)

end Detector

end Retrieval

end Part

/- Retrieval.Clean -/
section Part

/-! # Clean interpolation

Assume a binary coordinate description of the hidden data. If each coordinate can be read
as a sum over any sufficiently large set of clean rows, we can read products by removing
one chosen row in each term. Products of affine factors include all point indicators.
-/

namespace Retrieval

open Finset

variable {Γ B J I K : Type} {l T : ℕ} [Field K] [DecidableEq J]
  {C : Γ → Grid J I K} {β : Γ → B → K}

def Readable (l T : ℕ) (C : Γ → Grid J I K) (β : Γ → B → K) : Prop :=
  ∀ (b : B) (S : Finset J), T < S.card →
    ∃ V : J → Grid J I K → K, (∀ j ∈ S, V j ∈ Free K I l {j}) ∧
      ∀ γ, β γ b = ∑ j ∈ S, V j (C γ)

theorem clean_product [Nonempty I] [NeZero l] (r : Readable l T C β)
    (c : B → K) (D : Finset B) (S : Finset J) (hs : D.card + T ≤ S.card) :
    ∃ P ∈ Free K I l S, ∀ γ, P (C γ) = ∏ b ∈ D, (c b + β γ b) := by
  classical
  induction D using Finset.induction_on generalizing S with
  | empty => exact ⟨_, Rows.const 1, by simp⟩
  | insert b D hb ih =>
    rw [card_insert_of_notMem hb] at hs
    obtain ⟨V, hv, he⟩ := r b S (by omega)
    obtain ⟨P, hp, hp'⟩ := ih S (by omega)
    choose Q hq hq' using fun j : J =>
      ih (S.erase j) (by rw [card_erase_eq_ite]; split <;> omega)
    refine ⟨c b • P + ∑ j ∈ S, V j * Q j, ?_, ?_⟩
    · refine Submodule.add_mem _ (Submodule.smul_mem _ _ hp)
        (Submodule.sum_mem _ fun j hj => ?_)
      exact Free.mono (union_subset (singleton_subset_iff.mpr hj) (erase_subset _ _))
        (Rows.disjoint_mul (hv j hj) (hq j) (by simp))
    · intro γ
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, prod_insert hb, he, add_mul,
        sum_mul, hp']
      simp only [Pi.mul_apply, hq']

variable [CharP K 2]

theorem clean_from_bits [Nonempty I] [NeZero l] [Fintype Γ] [Fintype B]
    (hinj : Function.Injective β) (hbit : ∀ γ b, β γ b = 0 ∨ β γ b = 1)
    (h : Readable l T C β) :
    Clean l C (Fintype.card B + T) := by
  classical
  intro S hs G
  choose P hp he using fun γ =>
    clean_product h (fun b => 1 + β γ b) univ S (by simpa using hs)
  refine ⟨∑ γ, G γ • P γ, Submodule.sum_mem _ (fun γ _ => Submodule.smul_mem _ _ (hp γ)),
    fun γ => ?_⟩
  rw [Finset.sum_apply, sum_eq_single_of_mem γ (mem_univ _)]
  · simp [he, add_assoc, CharTwo.add_self_eq_zero]
  · intro δ _ hd
    have hn : ∃ b, β δ b ≠ β γ b := by
      by_contra! h
      exact hd (hinj (funext h))
    obtain ⟨b, hb⟩ := hn
    have hz : 1 + β δ b + β γ b = 0 := by
      rcases hbit δ b with h | h <;> rcases hbit γ b with h' | h' <;>
        simp_all only [add_zero, CharTwo.add_self_eq_zero, ne_eq, not_true_eq_false]
    rw [Pi.smul_apply, he, prod_eq_zero (mem_univ b) hz, smul_zero]

end Retrieval

end Part

/- Retrieval.Correct -/
section Part

/-! # Correction by increasing the error support

To correct one further support D, split each desired error factor into two equal factors
using a square root in the Frobenius cycle. A detector supplies the first factor at each
position. If it is nonzero, the reserve rows are clean. The reserve then supplies clean
values to subtract from the observations at D. The two factors can use the same row
because their product there is a square.
-/

namespace Retrieval

open Finset

variable {Γ J I K : Type} {l d b : ℕ} [Field K] [CharP K 2] [DecidableEq J]
  {C : Γ → Grid J I K} {S D : Finset J}

omit [CharP K 2] [DecidableEq J] in
theorem square_rowMon (cycle : ∀ x : K, x ^ (2 ^ l) = x)
    (a : J → Atom I l) (E : Grid J I K) :
    rowMon D (rootAtom ∘ a) E * rowMon D (rootAtom ∘ a) E = rowMon D a E := by
  simp only [rowMon, ← prod_mul_distrib, Function.comp_apply, readAtom_root_sq cycle]

/-- Recover a clean coefficient times one prescribed product of errors. The result vanishes
on every competing support of the same or smaller size. -/
theorem correct_product (cycle : ∀ x : K, x ^ (2 ^ l) = x)
    (clean : Clean l C d) (det : Detects l C b) (hD : D ⊆ S)
    (hS : 2 * D.card + b + d ≤ S.card) (a : J → Atom I l) (G : Γ → K) :
    ∃ Q ∈ Free K I l S, ∀ γ E L, L.card ≤ D.card →
      Q (C γ + keep E L) = if L = D then rowMon D a E * G γ else 0 := by
  let r := rootAtom ∘ a
  obtain ⟨U, hu, hcard, P, hp⟩ := det S D hD (by omega) r
  let T := S \ U
  have ht : d ≤ T.card := by
    unfold T
    rw [card_sdiff_of_subset hu]; omega
  choose H hH hval using fun A : Finset J =>
    clean T ht (fun γ => rowMon (D \ A) r (C γ) * G γ)
  let W : Grid J I K → K := ∑ A ∈ D.powerset, rowMon A r * H A
  have hw : W ∈ Rows K (D ∪ T) (pins D r) := by
    refine Submodule.sum_mem _ fun A ha => ?_
    have h1 : rowMon A r ∈ Rows K D (pins D r) :=
      rowMon_mem (mem_powerset.mp ha) _ fun _ _ _ => rfl
    have h2 : H A ∈ Rows K T (pins D r) := by
      refine Rows.weaken (Subset.refl _) ?_ (hH A)
      intro j hj _ _ hj'
      exact ((mem_sdiff.mp hj).2 (hp.sub hj')).elim
    have hdis : Disjoint D T := disjoint_left.mpr fun _ hj hj' =>
      (mem_sdiff.mp hj').2 (hp.sub hj)
    exact Rows.disjoint_mul h1 h2 hdis
  refine ⟨P * W, ?_, ?_⟩
  · have hm : P * W ∈ Free K I l (U ∪ (D ∪ T)) := by
      refine Rows.mul hp.mem hw (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) ?_
      intro j hjU hjS i i' hi hi'
      by_cases hjD : j ∈ D
      · exact ⟨cycle, (hi hjD).trans (hi' hjD).symm, trivial⟩
      · exact False.elim ((mem_sdiff.mp ((mem_union.mp hjS).resolve_left hjD)).2 hjU)
    exact Free.mono (union_subset hu (union_subset hD sdiff_subset)) hm
  · intro γ E L hl
    have he : L = D → P (C γ + keep E L) = rowMon D r E := by
      rintro rfl
      exact hp.exactOn _ _
    rw [Pi.mul_apply]
    by_cases hn : P (C γ + keep E L) = 0
    · rw [hn, zero_mul]
      split
      · rename_i h
        have h0 := (he h).symm.trans hn
        rw [← square_rowMon cycle, show rowMon D (rootAtom ∘ a) E = 0 from h0,
          zero_mul, zero_mul]
      · rfl
    · have hL : L ⊆ U := by
        have hn' := hp.weight γ E L hn
        have heq : L ∩ U = L :=
          eq_of_subset_of_card_le inter_subset_left (hl.trans hn')
        exact (Finset.inter_eq_left.mp heq)
      have hr : ∀ A, H A (C γ + keep E L) = rowMon (D \ A) r (C γ) * G γ := by
        intro A
        rw [← hval A γ]
        exact Rows.depends (hH A) fun j hj => by
          have hj' : j ∉ L := fun h => (mem_sdiff.mp hj).2 (hL h)
          simp [keep, hj']
      have hW : W (C γ + keep E L) = rowMon D r (keep E L) * G γ := by
        unfold W
        rw [Finset.sum_apply]
        simp only [Pi.mul_apply, hr, ← mul_assoc, ← Finset.sum_mul, ← rowMon_mul_prod]
        have hcancel : (C γ + keep E L) + C γ = keep E L := by
          rw [add_comm (C γ), add_assoc]
          have hc : C γ + C γ = 0 := by ext; simp [CharTwo.add_self_eq_zero]
          rw [hc, add_zero]
        rw [hcancel]
      rw [hW]
      by_cases h : L = D
      · have hk : rowMon D r (keep E L) = rowMon D r E :=
          prod_congr rfl fun j hj => by simp [keep, h, hj]
        rw [if_pos h, he h, hk, ← mul_assoc]
        exact congrArg (· * G γ) (square_rowMon cycle a E)
      · have hnot : ¬ D ⊆ L := fun hh => h (eq_of_subset_of_card_le hh hl).symm
        obtain ⟨j, hj, hj'⟩ := not_subset.mp hnot
        have hz : rowMon D r (keep E L) = 0 :=
          prod_eq_zero hj (by simp [keep, hj'])
        rw [if_neg h, hz, zero_mul, mul_zero]

/-- Correct one support. All terms with a missing designated factor give zero difference. -/
theorem correct_difference (cycle : ∀ x : K, x ^ (2 ^ l) = x)
    (clean : Clean l C d) (det : Detects l C b) (hD : D ⊆ S)
    (hS : 2 * D.card + b + d ≤ S.card)
    {P : Grid J I K → K} (hP : P ∈ Free K I l S) :
    ∃ Q ∈ Free K I l S, ∀ γ E L, L.card ≤ D.card →
      Q (C γ + keep E L) = if L = D then diff P D (C γ) E else 0 := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
      obtain ⟨U, _, a, _, rfl⟩ := hP
      by_cases h : D ⊆ U
      · simp only [diff_rowMon, if_pos h]
        exact correct_product cycle clean det hD hS a (fun γ => rowMon (U \ D) a (C γ))
      · exact ⟨0, Submodule.zero_mem _, by simp [diff_rowMon, h]⟩
  | zero =>
      exact ⟨0, Submodule.zero_mem _, by simp [diff]⟩
  | add P Q _ _ hp hq =>
      obtain ⟨P', hP', hp'⟩ := hp
      obtain ⟨Q', hQ', hq'⟩ := hq
      refine ⟨P' + Q', Submodule.add_mem _ hP' hQ', fun γ E L hl => ?_⟩
      rw [Pi.add_apply, hp' γ E L hl, hq' γ E L hl, diff_add]
      split <;> simp
  | smul c P _ hp =>
      obtain ⟨P', hP', hp'⟩ := hp
      refine ⟨c • P', Submodule.smul_mem _ c hP', fun γ E L hl => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, hp' γ E L hl, diff_smul]
      split <;> simp

/-- Add all corrections of the next support size. At most one contributes. -/
theorem robust (cycle : ∀ x : K, x ^ (2 ^ l) = x)
    (clean : Clean l C d) (det : Detects l C b)
    {k : ℕ} (hS : 2 * k + b + d ≤ S.card) (g : Γ → K) :
    g ∈ Recover l C S k := by
  induction k with
  | zero =>
      obtain ⟨P, hp, hp'⟩ := clean S (by omega) g
      refine ⟨P, hp, fun γ E L _ hl => ?_⟩
      have : L = ∅ := card_eq_zero.mp (by omega)
      simp [this, hp']
  | succ k ih =>
      obtain ⟨P, hp, hp'⟩ := ih (by omega)
      let F := S.powersetCard (k + 1)
      have spec : ∀ D ∈ F, ∃ Q ∈ Free K I l S, ∀ γ E L, L.card ≤ k + 1 →
          Q (C γ + keep E L) = if L = D then diff P D (C γ) E else 0 := by
        intro D hD
        obtain ⟨hd, hk⟩ := mem_powersetCard.mp hD
        simpa [hk] using correct_difference cycle clean det hd (by omega) hp
      choose! Q hQ he using spec
      refine ⟨P + ∑ D ∈ F, Q D, Submodule.add_mem _ hp (Submodule.sum_mem _ hQ), ?_⟩
      intro γ E L hL hl
      rw [Pi.add_apply, Finset.sum_apply, sum_congr rfl fun D hD => he D hD γ E L hl,
        sum_ite_eq]
      by_cases h : L ∈ F
      · have hk := (mem_powersetCard.mp h).2
        have hn : L.Nonempty := card_pos.mp (by omega)
        have hδ := diff_of_agreement P (C γ) E hn (g γ) fun D hD =>
          hp' γ E D ((Finset.ssubset_iff_subset_ne.mp hD).1.trans hL)
            (by have := card_lt_card hD; omega)
        rw [if_pos h, hδ, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      · have hk : L.card ≤ k := by
          by_contra ht
          exact h (mem_powersetCard.mpr ⟨hL, by omega⟩)
        rw [if_neg h, add_zero, hp' γ E L hL hk]

end Retrieval

end Part

/- Retrieval.Determinant -/
section Part

/-! # A detector built from a determinant

Each observed position contributes a rank-one matrix. Thus a surviving determinant term
uses distinct positions. At the prescribed positions the matrices are diagonal, and clean
codewords contribute zero to the matrix.
-/

namespace Retrieval

open Finset Matrix

namespace CheckMatrix

variable {Γ J I K : Type} {l : ℕ} [Field K] [DecidableEq J]
  {D : Finset J} (U : Finset J) (a : J → Atom I l) (w : D → J → K) (u : J → D → K)

noncomputable def mat (X : Grid J I K) (d : D) : D → K :=
  ∑ j ∈ U, (w d j * readAtom (a d) (X j)) • u j

noncomputable def test (X : Grid J I K) : K :=
  Matrix.detRowAlternating (mat U a w u X)

noncomputable def coef (f : D → J) : K :=
  Matrix.detRowAlternating (u ∘ f) * ∏ d, w d (f d)

theorem expand (X : Grid J I K) :
    test U a w u X =
      ∑ f ∈ Fintype.piFinset (fun _ : D => U),
        coef w u f * ∏ d : D, readAtom (a d) (X (f d)) := by
  let A : (↥D → K) [⋀^↥D]→ₗ[K] K := Matrix.detRowAlternating
  let V (d : D) (j : J) : D → K := (w d j * readAtom (a d) (X j)) • u j
  change A.toMultilinearMap (fun d => ∑ j ∈ U, V d j) = _
  rw [A.toMultilinearMap.map_sum_finset V (fun _ => U)]
  refine sum_congr rfl fun f _ => ?_
  change A (fun d => (w d (f d) * readAtom (a d) (X (f d))) • (u ∘ f) d) =
    (A (u ∘ f) * ∏ d, w d (f d)) * ∏ d : D, readAtom (a d) (X (f d))
  rw [A.map_smul_univ, smul_eq_mul, prod_mul_distrib]
  ring

theorem inj {f : D → J} (hf : coef w u f ≠ 0) : Function.Injective f := by
  intro i j he
  by_contra hn
  have hz : Matrix.detRowAlternating (u ∘ f) = 0 :=
    Matrix.detRowAlternating.map_eq_zero_of_eq _ (by simp [he]) hn
  exact (mul_ne_zero_iff.mp hf).1 hz

theorem member (hw : ∀ (d : D) (j : J), j ∈ D → d.val ≠ j → w d j = 0) :
    test U a w u ∈ Rows K U (pins D a) := by
  have ht : test U a w u =
      ∑ f ∈ Fintype.piFinset (fun _ : D => U), coef w u f •
        (fun X : Grid J I K => ∏ d : D, readAtom (a d) (X (f d))) := by
    funext X
    rw [expand, Finset.sum_apply]
    rfl
  rw [ht]
  refine Submodule.sum_mem _ fun f hf => ?_
  by_cases hn : coef w u f = 0
  · rw [hn, zero_smul]; exact Submodule.zero_mem _
  apply Submodule.smul_mem
  have hi := inj w u hn
  let b := Function.extend f (fun d : D => a d) a
  have hb (d : D) : b (f d) = a d := hi.extend_apply _ _ d
  have he : (fun X : Grid J I K => ∏ d : D, readAtom (a d) (X (f d))) =
      rowMon (univ.image f) b := by
    funext X
    rw [rowMon, prod_image hi.injOn]
    simp [hb]
  rw [he]
  refine rowMon_mem (image_subset_iff.mpr (fun d _ => Fintype.mem_piFinset.mp hf d)) b ?_
  intro j hj hjD
  obtain ⟨d, _, rfl⟩ := mem_image.mp hj
  rw [hb]
  congr 1
  by_contra hne
  exact prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).2 d (mem_univ _) (hw d _ hjD hne)

/-- The normalized weights reduce a designated error to the corresponding diagonal entry. -/
theorem diag (hdu : D ⊆ U) (hw : ∀ (d : D) (j : J), j ∈ D →
    w d j = if d.val = j then 1 else 0)
    (hu : ∀ d e : D, u d e = if d = e then 1 else 0)
    (E : Grid J I K) : test U a w u (keep E D) = rowMon D a E := by
  let v (d : D) := readAtom (a d) (E d)
  have he : mat U a w u (keep E D) = diagonal v := by
    funext d e
    unfold mat
    rw [sum_eq_single_of_mem d.val (hdu d.property)]
    · simp [hw d _ d.property, keep, d.property, hu d e, diagonal_apply, v]
    · intro j _ hj
      by_cases h : j ∈ D
      · simp [hw d j h, Ne.symm hj]
      · simp [keep, h]
  rw [test, he]
  change Matrix.det (diagonal v) = _
  rw [Matrix.det_diagonal]
  exact prod_coe_sort D (fun j => readAtom (a j) (E j))

theorem count (E : Grid J I K) (L : Finset J) (hn : test U a w u (keep E L) ≠ 0) :
    D.card ≤ (L ∩ U).card := by
  rw [expand] at hn
  obtain ⟨f, hf, he⟩ := exists_ne_zero_of_sum_ne_zero hn
  have h := mul_ne_zero_iff.mp he
  have sub : univ.image f ⊆ L ∩ U := by
    refine image_subset_iff.mpr fun d hd => mem_inter.mpr ⟨?_, Fintype.mem_piFinset.mp hf d⟩
    by_contra ht
    exact prod_ne_zero_iff.mp h.2 d hd (by simp [keep, ht])
  simpa only [card_image_of_injective _ (inj w u h.1), card_univ, Fintype.card_coe] using
    card_le_card sub

theorem detects [CharP K 2] (C : Γ → Grid J I K) (hdu : D ⊆ U)
    (hw : ∀ (d : D) (j : J), j ∈ D → w d j = if d.val = j then 1 else 0)
    (hu : ∀ d e : D, u d e = if d = e then 1 else 0)
    (hclean : ∀ γ, mat U a w u (C γ) = 0) :
    Detector C D U a (test U a w u) := by
  have hz (γ) (X : Grid J I K) : test U a w u (C γ + X) = test U a w u X := by
    have he : mat U a w u (C γ + X) = mat U a w u (C γ) + mat U a w u X := by
      funext d
      simp only [mat, Pi.add_apply, readAtom_add, mul_add, add_smul, sum_add_distrib]
    rw [test, he, hclean, zero_add]
    rfl
  refine ⟨hdu, member U a w u ?_, fun γ E => (hz _ _).trans (diag U a w u hdu hw hu E),
    fun γ E L hn => count U a w u E L (by simpa only [hz] using hn)⟩
  exact fun d j hj hn => (hw d j hj).trans (if_neg hn)

end CheckMatrix

end Retrieval

end Part

/- Retrieval.Groups -/
section Part

/-! # Allocate disjoint sets of auxiliary rows by color

A detector on a single color class is enough. Each class gets its own auxiliary rows
outside all the prescribed errors.
-/

namespace Retrieval

open Finset

variable {Γ J I K L : Type} {l : ℕ} [Field K] [DecidableEq J] {C : Γ → Grid J I K}

theorem detectors_by_color [Fintype L] (b : ℕ) (color : J → Atom I l → L)
    (single : ∀ (D U : Finset J), D ⊆ U → U.card = 2 * D.card + b →
      ∀ a : J → Atom I l, ∀ c : L, (∀ j ∈ D, color j (a j) = c) →
      ∃ P, Detector C D U a P) :
    Detects l C (Fintype.card L * b) := by
  classical
  intro S D hD hS a
  suffices h : ∀ (R : Finset L) (S D : Finset J), D ⊆ S →
      2 * D.card + R.card * b ≤ S.card → (∀ j ∈ D, color j (a j) ∈ R) →
      ∃ U ⊆ S, U.card ≤ 2 * D.card + R.card * b ∧ ∃ P, Detector C D U a P by
    simpa using h univ S D hD (by simpa using hS) (by simp)
  intro R
  induction R using Finset.induction_on with
  | empty =>
      intro S D _ _ hc
      have hd : D = ∅ := eq_empty_of_forall_notMem fun j hj => notMem_empty _ (hc j hj)
      subst D
      exact ⟨∅, empty_subset _, Nat.zero_le _, _, Detector.empty C a⟩
  | insert c R hc ih =>
      intro S D hd hs ha
      rw [card_insert_of_notMem hc, add_mul, one_mul] at hs ⊢
      let F := D.filter (fun j => color j (a j) = c)
      have hf : F ⊆ D := filter_subset _ _
      have hfc := card_le_card hf
      obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq
        (show F.card + b ≤ (S \ D).card by rw [card_sdiff_of_subset hd]; omega)
      have had : Disjoint D A := disjoint_left.mpr fun _ hj hj' =>
        (mem_sdiff.mp (hA hj')).2 hj
      let U := F ∪ A
      have hu : U ⊆ S := union_subset (hf.trans hd) (hA.trans sdiff_subset)
      have huc : U.card = 2 * F.card + b := by
        rw [show U = F ∪ A from rfl, card_union_of_disjoint (had.mono_left hf), hAc]; omega
      obtain ⟨P, hp⟩ := single F U subset_union_left huc a c
        (fun _ hj => (mem_filter.mp hj).2)
      have hds : D \ F ⊆ S \ U := by
        intro j hj
        obtain ⟨hj, hj'⟩ := mem_sdiff.mp hj
        exact mem_sdiff.mpr ⟨hd hj, fun h => disjoint_left.mp had hj
          ((mem_union.mp h).resolve_left hj')⟩
      have hdc := card_sdiff_of_subset hf
      obtain ⟨V, hv, hvc, Q, hq⟩ := ih (S \ U) (D \ F) hds
        (by rw [card_sdiff_of_subset hu]; omega)
        (fun j hj => (mem_insert.mp (ha j (mem_sdiff.mp hj).1)).resolve_left
          fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1, h⟩))
      have hdv : Disjoint U V := disjoint_left.mpr fun _ hj hj' =>
        (mem_sdiff.mp (hv hj')).2 hj
      refine ⟨U ∪ V, union_subset hu (hv.trans sdiff_subset), ?_, P * Q, ?_⟩
      · rw [card_union_of_disjoint hdv]; omega
      · have hh := hp.union hq hdv
        rwa [union_sdiff_of_subset hf] at hh

end Retrieval

end Part

/- Retrieval.PolynomialCode -/
section Part

/-! # Evaluation codes

We use several polynomials evaluated at the same distinct points. Lagrange interpolation
provides detector weights. A product of two Lagrange basis polynomials times a clean word
has degree below the leading coefficient that the weights extract.
-/

namespace Retrieval

open Finset Polynomial

variable {Γ J I K : Type} {T l : ℕ} [Field K] [DecidableEq J]

noncomputable def encode (p : Γ → I → K[X]) (z : J → K) (γ : Γ) : Grid J I K :=
  fun j i => (p γ i).eval (z j)

theorem deg_lt_of_nat_lt {f : K[X]} {n : ℕ} (h : f.natDegree < n) :
    f.degree < n := by
  refine degree_le_natDegree.trans_lt ?_
  exact_mod_cast h

namespace PolynomialCode

variable {z : J → K} {D U : Finset J}

theorem check_eq_zero (hz : Function.Injective z) {P : K[X]}
    (hp : P.natDegree < U.card - 1) :
    ∑ j ∈ U, P.eval (z j) * Lagrange.nodalWeight U z j = 0 := by
  have he := Lagrange.coeff_eq_sum (s := U) hz.injOn
    (deg_lt_of_nat_lt (f := P) (by omega))
  rw [coeff_eq_zero_of_natDegree_lt hp] at he
  simpa only [div_eq_mul_inv, Lagrange.nodalWeight, prod_inv_distrib] using he.symm

theorem basis_val (hz : Function.Injective z) (d : D) (j : J) (hj : j ∈ D) :
    (Lagrange.basis D z d).eval (z j) = if d.val = j then 1 else 0 := by
  split
  · next h => subst j; exact Lagrange.eval_basis_self hz.injOn d.property
  · next h => exact Lagrange.eval_basis_of_ne h hj

theorem clean_sum (hz : Function.Injective z) (hu : U.card = 2 * D.card + T)
    {P : K[X]} (hp : P.natDegree < T) (d e : D) :
    ∑ j ∈ U, ((Lagrange.basis D z d).eval (z j) * P.eval (z j)) *
        ((Lagrange.basis D z e).eval (z j) * Lagrange.nodalWeight U z j /
          Lagrange.nodalWeight U z e) = 0 := by
  have hd : 0 < D.card := card_pos.mpr ⟨_, d.property⟩
  have hdeg : ((Lagrange.basis D z d * P) * Lagrange.basis D z e).natDegree <
      U.card - 1 := by
    refine natDegree_mul_le.trans_lt (lt_of_le_of_lt (Nat.add_le_add_right
      natDegree_mul_le _) ?_)
    rw [Lagrange.natDegree_basis hz.injOn d.property,
      Lagrange.natDegree_basis hz.injOn e.property]
    omega
  have hh := check_eq_zero hz hdeg
  calc _ = (∑ j ∈ U, ((Lagrange.basis D z d * P) * Lagrange.basis D z e).eval (z j) *
              Lagrange.nodalWeight U z j) / Lagrange.nodalWeight U z e := by
            rw [sum_div]
            refine sum_congr rfl fun j _ => ?_
            simp only [eval_mul]
            ring
    _ = 0 := by rw [hh, zero_div]

theorem detects [CharP K 2] (hz : Function.Injective z) (p : Γ → I → K[X])
    (hp : ∀ γ i, (p γ i).natDegree < T) :
    Detects l (encode p z) (l * T) := by
  rw [show l * T = Fintype.card (Fin l) * T by simp]
  apply detectors_by_color (L := Fin l) T (fun _ a => a.2)
  intro D U hd hu a h ha
  let φ := iterateFrobenius K 2 h.val
  let w (d : D) (j : J) := φ ((Lagrange.basis D z d).eval (z j))
  let u (j : J) (e : D) :=
    φ ((Lagrange.basis D z e).eval (z j) * Lagrange.nodalWeight U z j /
      Lagrange.nodalWeight U z e)
  refine ⟨_, CheckMatrix.detects U a w u (encode p z) hd ?_ ?_ ?_⟩
  · intro d j hj
    unfold w
    rw [basis_val hz d j hj]
    split <;> simp
  · intro d e
    unfold u
    rw [basis_val hz e _ d.property]
    by_cases hde : d = e
    · subst e
      simp [div_self (Lagrange.nodalWeight_ne_zero hz.injOn (hd d.property))]
    · have hne : e.val ≠ d.val := fun h => hde (Subtype.ext h.symm)
      simp [hne, hde]
  · intro γ
    funext d e
    have hc := clean_sum hz hu (hp γ (a d).1) d e
    have hh := congrArg φ hc
    rw [map_sum, map_zero] at hh
    simp only [CheckMatrix.mat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) hh
    have hpow : readAtom (a d) (encode p z γ j) =
        φ ((p γ (a d).1).eval (z j)) := by
      unfold readAtom encode
      rw [ha _ d.property]
      rfl
    rw [hpow]
    simp only [w, u, map_mul]

end PolynomialCode

end Retrieval

end Part

/- Retrieval.Evaluation -/
section Part

/-! # Reading arbitrary functions of binary coefficient vectors

We project to several polynomials with binary coefficients. The evaluation symbols lie in
a larger field. A product of projected coefficient bits requires one clean position per bit,
plus only the length of one polynomial for interpolation.
-/

namespace Retrieval

open Finset Polynomial

/-- A tuple of binary polynomials with a common length bound. -/
abbrev Words (K I : Type) [Field K] (T : ℕ) :=
  {p : I → K[X] // ∀ i, (p i).natDegree < T ∧
    ∀ r, (p i).coeff r = 0 ∨ (p i).coeff r = 1}

namespace Words

variable {J I K : Type} {T l : ℕ} [Field K]

noncomputable def bits (p : Words K I T) (b : I × Fin T) : K :=
  (p.val b.1).coeff b.2.val

theorem inj : Function.Injective (bits (K := K) (I := I) (T := T)) := by
  intro p q he
  apply Subtype.ext
  funext i
  ext r
  by_cases hr : r < T
  · exact congrFun he (i, ⟨r, hr⟩)
  · rw [coeff_eq_zero_of_natDegree_lt ((p.property i).1.trans_le (le_of_not_gt hr)),
      coeff_eq_zero_of_natDegree_lt ((q.property i).1.trans_le (le_of_not_gt hr))]

variable [DecidableEq J] {z : J → K} [NeZero l]

theorem readable (hz : Function.Injective z) :
    Readable l T (encode (fun p : Words K I T => p.val) z) bits := by
  intro b S hs
  let w (j : J) := (Lagrange.basis S z j).coeff b.2.val
  refine ⟨fun j => w j • fun X => X j b.1,
    fun j _ => Submodule.smul_mem _ _ (Free.entry (mem_singleton_self j) _), fun p => ?_⟩
  have he := Lagrange.eq_interpolate (s := S) hz.injOn
    (deg_lt_of_nat_lt ((p.property b.1).1.trans hs))
  have hc := congrArg (fun P : K[X] => P.coeff b.2.val) he
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul] at hc
  change _ = ∑ j ∈ S, w j * (p.val b.1).eval (z j)
  exact hc.trans (sum_congr rfl fun _ _ => mul_comm _ _)

theorem clean [Fintype K] [CharP K 2] [Fintype I] [Nonempty I]
    (hz : Function.Injective z) :
    Clean l (encode (fun p : Words K I T => p.val) z) (Fintype.card I * T + T) := by
  classical
  let _ : Fintype (Words K I T) := Fintype.ofInjective bits inj
  simpa using clean_from_bits inj
    (fun p b => (p.property b.1).2 b.2.val) (readable (l := l) (T := T) (I := I) hz)

theorem recovery [Fintype K] [CharP K 2] [Fintype I] [Nonempty I]
    (hz : Function.Injective z) (cycle : ∀ x : K, x ^ (2 ^ l) = x)
    {k : ℕ} {S : Finset J} (hs : 2 * k + l * T + (Fintype.card I * T + T) ≤ S.card)
    (G : Words K I T → K) :
    G ∈ Recover l (encode (fun p : Words K I T => p.val) z) S k :=
  robust cycle (clean hz)
    (PolynomialCode.detects hz _ (fun p i => (p.property i).1)) hs G

end Words

end Retrieval

end Part

/- Retrieval.Mix -/
section Part

/-! # Rowwise linear projection

An interpolant for projected rows gives an interpolant for the original rows. Applying
a linear map separately to every observed row preserves the restriction on products and
cannot introduce errors at new positions.
-/

namespace Retrieval

open Finset

variable {Γ Γ' J I I' B K : Type} {l : ℕ} [Field K] [DecidableEq J]

def mix (A : Finset B) (w : J → I' → B → K) (f : B → I)
    (X : Grid J I K) : Grid J I' K :=
  fun j i => ∑ b ∈ A, w j i b * X j (f b)

theorem mix_add_keep (A : Finset B) (w : J → I' → B → K) (f : B → I)
    (X E : Grid J I K) (D : Finset J) :
    mix A w f (X + keep E D) = mix A w f X + keep (mix A w f E) D := by
  funext j i
  by_cases hj : j ∈ D <;> simp [mix, keep, hj, mul_add, sum_add_distrib]

theorem Free.prod_single [Nonempty I] [NeZero l] {U : Finset J}
    {V : J → Grid J I K → K} (hv : ∀ j ∈ U, V j ∈ Free K I l {j}) :
    ∏ j ∈ U, V j ∈ Free K I l U := by
  induction U using Finset.induction_on with
  | empty => rw [prod_empty]; exact Rows.const 1
  | insert j U hj ih =>
    rw [prod_insert hj]
    simpa using Rows.disjoint_mul (hv j (mem_insert_self _ _))
      (ih (fun _ hi => hv _ (mem_insert_of_mem hi))) (by simp [hj])

variable [CharP K 2] [Nonempty I] [NeZero l]

theorem Free.mix {S : Finset J} {P : Grid J I' K → K} (hP : P ∈ Free K I' l S)
    (A : Finset B) (w : J → I' → B → K) (f : B → I) :
    (P ∘ mix A w f) ∈ Free K I l S := by
  induction hP using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h => exact Submodule.smul_mem _ c h
  | mem P hP =>
      obtain ⟨U, hu, a, _, rfl⟩ := hP
      let V (j : J) (X : Grid J I K) := readAtom (a j) (Retrieval.mix A w f X j)
      have hv : ∀ j ∈ U, V j ∈ Free K I l {j} := by
        intro j _
        let φ := iterateFrobenius K 2 (a j).2.val
        have he : V j = ∑ b ∈ A, φ (w j (a j).1 b) • (fun X : Grid J I K =>
            readAtom (f b, (a j).2) (X j)) := by
          funext X
          change φ (∑ b ∈ A, w j (a j).1 b * X j (f b)) = _
          rw [map_sum, Finset.sum_apply]
          exact sum_congr rfl fun b _ => map_mul φ _ _
        rw [he]
        exact Submodule.sum_mem _ (fun b _ => Submodule.smul_mem _ _
          (Rows.atom (mem_singleton_self j) _ trivial))
      have he : rowMon U a ∘ Retrieval.mix A w f = ∏ j ∈ U, V j := by
        funext X
        rw [Finset.prod_apply]
        rfl
      rw [he]
      exact Free.mono hu (Free.prod_single hv)

theorem Recover.mix {S : Finset J} {k : ℕ} {C : Γ → Grid J I K}
    {C' : Γ' → Grid J I' K} {g : Γ' → K}
    (hg : g ∈ Recover l C' S k) (p : Γ → Γ') (A : Finset B)
    (w : J → I' → B → K) (f : B → I)
    (h : ∀ γ, C' (p γ) = mix A w f (C γ)) :
    g ∘ p ∈ Recover l C S k := by
  obtain ⟨P, hp, hp'⟩ := hg
  refine ⟨_, Free.mix hp A w f, fun γ E L hs hk => ?_⟩
  rw [Function.comp_apply, mix_add_keep, ← h]
  exact hp' _ _ _ hs hk

end Retrieval

end Part

/- Retrieval.Polarization -/
section Part

/-! # Binary polarization and the ordering of coefficient shifts

Summing a product of row sums over every subset of the columns leaves just the permutations.
We assign distinct slots to the factors so that every contributing permutation except the
identity strictly increases the sum of squares of the coefficient indices.
-/

namespace Retrieval

open Finset

namespace Polarization

variable {B Γ K : Type} [Fintype B] [DecidableEq B] [Field K] [CharP K 2]

theorem subset_sum (D : Finset B) (v : K) :
    ∑ S : Finset B, (if D ⊆ S then v else 0) = if D = univ then v else 0 := by
  let g (U : Finset B) := if D = U then v else 0
  have he (S : Finset B) : ∑ U ∈ S.powerset, g U = if D ⊆ S then v else 0 := by
    simp [g, mem_powerset]
  simpa only [he, powerset_univ] using sum_powerset_twice g univ

omit [CharP K 2] in
theorem product (M : B → B → K) (S : Finset B) :
    ∏ i, ∑ j ∈ S, M i j =
      ∑ f : B → B, if univ.image f ⊆ S then ∏ i, M i (f i) else 0 := by
  have he (i : B) : ∑ j ∈ S, M i j = ∑ j, if j ∈ S then M i j else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [he]
  rw [Fintype.prod_sum (κ := fun _ : B => B)]
  refine sum_congr rfl fun f _ => ?_
  split
  · next h => exact prod_congr rfl fun i hi => if_pos (h (mem_image_of_mem f hi))
  · next h =>
      obtain ⟨j, hj, hj'⟩ := not_subset.mp h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact prod_eq_zero hi (if_neg hj')

/-- Extract the diagonal product from the subset evaluations and the off-diagonal
permutation products. No assumption on the size of the field is needed. -/
theorem diagonal (V : Submodule K (Γ → K)) (M : B → B → Γ → K)
    (hp : ∀ S : Finset B, (fun γ => ∏ i, ∑ j ∈ S, M i j γ) ∈ V)
    (ho : ∀ f : B → B, Function.Bijective f → f ≠ id →
      (fun γ => ∏ i, M i (f i) γ) ∈ V) :
    (fun γ => ∏ i, M i i γ) ∈ V := by
  let v (f : B → B) (γ : Γ) :=
    if univ.image f = univ then ∏ i, M i (f i) γ else 0
  have he : ∑ f : B → B, v f =
      ∑ S : Finset B, (fun γ => ∏ i, ∑ j ∈ S, M i j γ) := by
    funext γ
    simp only [Finset.sum_apply]
    have h := fun S => product (fun i j => M i j γ) S
    rw [sum_congr rfl (fun S _ => h S), sum_comm (s := (univ : Finset (Finset B)))]
    exact sum_congr rfl fun f _ => (subset_sum (univ.image f) _).symm
  have hall : ∑ f : B → B, v f ∈ V := by
    rw [he]
    exact Submodule.sum_mem _ (fun S _ => hp S)
  have hrest : ∑ f ∈ univ.erase (id : B → B), v f ∈ V := by
    refine Submodule.sum_mem _ fun f hf => ?_
    by_cases h : univ.image f = univ
    · have hsur : Function.Surjective f := by
        intro j
        have hj : j ∈ univ.image f := by rw [h]; simp
        obtain ⟨i, _, hi⟩ := mem_image.mp hj
        exact ⟨i, hi⟩
      simpa only [v, h, ↓reduceIte] using ho f
        (Finite.surjective_iff_bijective.mp hsur) (mem_erase.mp hf).1
    · have hz : v f = 0 := by funext γ; simp [v, h]
      rw [hz]; exact Submodule.zero_mem _
  rw [← add_sum_erase _ v (mem_univ id)] at hall
  have hdiag : v id ∈ V := by simpa using V.sub_mem hall hrest
  simpa [v] using hdiag

omit [DecidableEq B] in
theorem shifts {G : Type} [Fintype G] {w : ℕ} (r : B → ℕ)
    (h : Fintype.card B ≤ Fintype.card G * w) :
    ∃ (g : B → G) (s : B → ℕ), (∀ j, s j < w) ∧
      ∀ f : B → B, Function.Bijective f → f ≠ id → (∀ j, g j = g (f j)) →
      ∀ r' : B → ℕ, (∀ j, r' j + s (f j) = r j + s j) →
        ∑ j, r j ^ 2 < ∑ j, r' j ^ 2 := by
  classical
  let score (e : B ↪ G × Fin w) := ∑ j, r j * (e j).2.val
  have hne : Nonempty (B ↪ G × Fin w) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e, _, he⟩ := exists_max_image univ score univ_nonempty
  let s (j : B) := (e j).2.val
  refine ⟨fun j => (e j).1, s, fun j => (e j).2.isLt, ?_⟩
  intro f hf hne hg r' hr
  let f' : B ↪ B := ⟨f, hf.1⟩
  have hscore : ∑ j, r j * s (f j) ≤ ∑ j, r j * s j :=
    he (f'.trans e) (mem_univ _)
  have hh (j : B) : r j ^ 2 + 2 * (r j * s j) ≤ r' j ^ 2 + 2 * (r j * s (f j)) := by
    have heq := congrArg (fun x => 2 * r j * x) (hr j)
    rcases le_total (r j) (r' j) with h | h <;> nlinarith
  have hstrict : ∃ j ∈ univ, r j ^ 2 + 2 * (r j * s j) <
      r' j ^ 2 + 2 * (r j * s (f j)) := by
    obtain ⟨j, hj⟩ : ∃ j, f j ≠ j := by
      by_contra! h
      exact hne (funext h)
    have hdiff : r j ≠ r' j := by
      intro h
      have hs : s j = s (f j) := by have := hr j; omega
      exact hj (e.injective (Prod.ext (hg j).symm (Fin.ext hs.symm)))
    refine ⟨j, mem_univ _, ?_⟩
    have heq := congrArg (fun x => 2 * r j * x) (hr j)
    rcases lt_or_gt_of_ne hdiff with h | h <;> nlinarith
  have he := sum_lt_sum (fun j _ => hh j) hstrict
  simp only [sum_add_distrib, ← mul_sum] at he
  omega

end Polarization

end Retrieval

end Part

/- Retrieval.Projection -/
section Part

/-! # Projecting a large set of binary polynomials

For each selected factor, assign a projected channel and a shift. A subset of the factors
specifies which shifted polynomials to add to each channel. These sums still have binary
coefficients. Polarization and descending induction on the sum of squares isolate the
desired product. The assignments and subsets affect only the interpolant.
-/

namespace Retrieval

open Finset Polynomial

theorem binary_sum {B K : Type} [Field K] [CharP K 2] (A : Finset B) (f : B → K)
    (h : ∀ i ∈ A, f i = 0 ∨ f i = 1) :
    ∑ i ∈ A, f i = 0 ∨ ∑ i ∈ A, f i = 1 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert j A hj ih =>
    rw [sum_insert hj]
    rcases h j (mem_insert_self _ _) with he | he <;>
      rcases ih (fun i hi => h i (mem_insert_of_mem hi)) with hh | hh <;>
      simp [he, hh, CharTwo.add_self_eq_zero]

namespace Projection

variable {Γ B J I G K : Type} {t w l k : ℕ} [Field K] [CharP K 2]
  [DecidableEq G] {p : Γ → I → K[X]} {z : J → K} {S : Finset J}

noncomputable def channel (p : Γ → I → K[X]) (A : Finset B)
    (i : B → I) (g : B → G) (s : B → ℕ) (γ : Γ) (u : G) : K[X] :=
  ∑ j ∈ A, if u = g j then X ^ s j * p γ (i j) else 0

theorem channel_word (ht : 0 < t) (hd : ∀ γ i, (p γ i).natDegree < t)
    (hb : ∀ γ i r, (p γ i).coeff r = 0 ∨ (p γ i).coeff r = 1)
    (A : Finset B) (i : B → I) (g : B → G) {s : B → ℕ} (hs : ∀ j, s j < w)
    (γ : Γ) (u : G) :
    (channel p A i g s γ u).natDegree < t + w ∧
      ∀ r, (channel p A i g s γ u).coeff r = 0 ∨
        (channel p A i g s γ u).coeff r = 1 := by
  unfold channel
  constructor
  · have hh (j : B) : (if u = g j then X ^ s j * p γ (i j) else 0).natDegree ≤ t + w - 1 := by
      split
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_X_pow]
        have := hd γ (i j)
        have := hs j
        omega
      · simp
    exact (natDegree_sum_le_of_forall_le A _ (fun j _ => hh j)).trans_lt (by omega)
  · intro r
    rw [finsetSum_coeff]
    refine binary_sum _ _ fun j _ => ?_
    by_cases h : u = g j
    · rw [if_pos h, coeff_X_pow_mul']
      split
      · exact hb _ _ _
      · exact Or.inl rfl
    · simp [h]

omit [CharP K 2] in
theorem channel_eval (A : Finset B) (i : B → I) (g : B → G) (s : B → ℕ)
    (γ : Γ) :
    encode (channel p A i g s) z γ =
      mix A (fun j u b => if u = g b then z j ^ s b else 0) i (encode p z γ) := by
  funext j u
  unfold encode channel mix
  rw [eval_finsetSum]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : u = g b <;> simp [h]

noncomputable def entry (p : Γ → I → K[X]) (i : B → I) (r : B → ℕ) (g : B → G)
    (s : B → ℕ) (u j : B) (γ : Γ) : K :=
  (if g u = g j then X ^ s j * p γ (i j) else 0).coeff (r u + s u)

variable [Fintype K] [NeZero l] [DecidableEq J] [Nonempty I]
  [Fintype G] [Nonempty G] [Fintype B] [DecidableEq B]

omit [DecidableEq B] in
theorem subset_product (ht : 0 < t) (hd : ∀ γ i, (p γ i).natDegree < t)
    (hb : ∀ γ i r, (p γ i).coeff r = 0 ∨ (p γ i).coeff r = 1)
    (hz : Function.Injective z) (cycle : ∀ x : K, x ^ (2 ^ l) = x)
    (hc : 2 * k + l * (t + w) + (Fintype.card G * (t + w) + (t + w)) ≤ S.card)
    (A : Finset B) (i : B → I) (r : B → ℕ) (g : B → G)
    {s : B → ℕ} (hs : ∀ j, s j < w) :
    (fun γ => ∏ u, ∑ j ∈ A, entry p i r g s u j γ) ∈ Recover l (encode p z) S k := by
  let q (γ : Γ) : Words K G (t + w) :=
    ⟨channel p A i g s γ, channel_word ht hd hb A i g hs γ⟩
  let H (F : Words K G (t + w)) := ∏ u, (F.val (g u)).coeff (r u + s u)
  have he : (fun γ => ∏ u, ∑ j ∈ A, entry p i r g s u j γ) = H ∘ q := by
    funext γ
    simp [H, q, entry, channel]
  rw [he]
  exact Recover.mix (Words.recovery hz cycle hc H) q A
    (fun j u b => if u = g b then z j ^ s b else 0) i
    (fun γ => channel_eval A i g s γ)

omit [CharP K 2] [Fintype K] [DecidableEq G] [Fintype G] [Nonempty G] [DecidableEq B] in
theorem square_bound {r : B → ℕ} (hr : ∀ j, r j < t) :
    ∑ j, r j ^ 2 ≤ Fintype.card B * t ^ 2 := by
  calc _ ≤ ∑ _j : B, t ^ 2 := sum_le_sum fun j _ =>
              Nat.pow_le_pow_left (hr j).le _
    _ = _ := by simp

/-- Descending induction on the sum of squares. A surviving nonidentity permutation
increases this sum strictly. The indices of its factors need not be distinct. -/
theorem project (ht : 0 < t) (hd : ∀ γ i, (p γ i).natDegree < t)
    (hb : ∀ γ i r, (p γ i).coeff r = 0 ∨ (p γ i).coeff r = 1)
    (hz : Function.Injective z) (cycle : ∀ x : K, x ^ (2 ^ l) = x)
    (hc : 2 * k + l * (t + w) + (Fintype.card G * (t + w) + (t + w)) ≤ S.card)
    (hslots : Fintype.card B ≤ Fintype.card G * w)
    (i : B → I) (r : B → ℕ) (hr : ∀ j, r j < t) :
    (fun γ => ∏ j, (p γ (i j)).coeff (r j)) ∈ Recover l (encode p z) S k := by
  suffices hh : ∀ n : ℕ, ∀ (i : B → I) (r : B → ℕ), (∀ j, r j < t) →
      Fintype.card B * t ^ 2 - ∑ j, r j ^ 2 = n →
      (fun γ => ∏ j, (p γ (i j)).coeff (r j)) ∈ Recover l (encode p z) S k from
    hh _ i r hr rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i r hr hn
    obtain ⟨g, s, hs, hinc⟩ := Polarization.shifts r hslots
    have he : (fun γ => ∏ j, (p γ (i j)).coeff (r j)) =
        (fun γ => ∏ j, entry p i r g s j j γ) := by
      funext γ
      simp only [entry, ↓reduceIte, coeff_X_pow_mul]
    rw [he]
    refine Polarization.diagonal _ (entry p i r g s)
      (fun A => subset_product ht hd hb hz cycle hc A i r g hs) ?_
    intro f hf hne
    by_cases hzero : (fun γ => ∏ j, entry p i r g s j (f j) γ) = 0
    · rw [hzero]; exact Submodule.zero_mem _
    obtain ⟨γ, hv⟩ : ∃ γ, ∏ j, entry p i r g s j (f j) γ ≠ 0 := by
      by_contra! h
      exact hzero (funext h)
    let r' (j : B) := r j + s j - s (f j)
    have hvalid (j : B) : g j = g (f j) ∧ s (f j) ≤ r j + s j ∧ r' j < t := by
      have h := prod_ne_zero_iff.mp hv j (mem_univ _)
      unfold entry at h
      by_cases hg : g j = g (f j)
      · rw [if_pos hg, coeff_X_pow_mul'] at h
        by_cases hs : s (f j) ≤ r j + s j
        · refine ⟨hg, hs, ?_⟩
          by_contra! h'
          rw [if_pos hs] at h
          exact h (coeff_eq_zero_of_natDegree_lt ((hd _ _).trans_le h'))
        · simp [hs] at h
      · simp [hg] at h
    have hi := hinc f hf hne (fun j => (hvalid j).1) r'
      (fun j => Nat.sub_add_cancel (hvalid j).2.1)
    have hr' := fun j => (hvalid j).2.2
    have he' : (fun γ => ∏ j, entry p i r g s j (f j) γ) =
        (fun γ => ∏ j, (p γ (i (f j))).coeff (r' j)) := by
      funext γ
      refine prod_congr rfl fun j _ => ?_
      unfold entry
      rw [if_pos (hvalid j).1, coeff_X_pow_mul', if_pos (hvalid j).2.1]
    rw [he']
    exact ih _ (by have := square_bound hr'; omega) (i ∘ f) r' hr' rfl

end Projection

end Retrieval

end Part

/- Retrieval.Raw -/
section Part

/-! # The common linear measurements

Pack the binary input into rows of length t and view each row as the coefficients of a
polynomial. All products use this same raw code, irrespective of how their coefficients
are projected in the interpolant.
-/

namespace Retrieval

open Finset Polynomial

namespace Raw

variable {n t l k : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]

def padded (x : Bits n) (i : ℕ) : ZMod 2 :=
  if h : i < n then x ⟨i, h⟩ else 0

noncomputable def poly (K : Type) [Field K] [Algebra (ZMod 2) K]
    (t : ℕ) (x : Bits n) (i : Fin (n / t + 1)) : K[X] :=
  ∑ r ∈ range t, C (algebraMap (ZMod 2) K (padded x (t * i.val + r))) * X ^ r

theorem degree (ht : 0 < t) (x : Bits n) (i : Fin (n / t + 1)) :
    (poly K t x i).natDegree < t := by
  refine (natDegree_sum_le_of_forall_le (range t) _ (n := t - 1) ?_).trans_lt (by omega)
  intro r hr
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, natDegree_X_pow]
  have := mem_range.mp hr
  omega

theorem coeff (x : Bits n) (i : Fin (n / t + 1)) (r : ℕ) :
    (poly K t x i).coeff r =
      if r < t then algebraMap (ZMod 2) K (padded x (t * i.val + r)) else 0 := by
  unfold poly
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]

theorem coeff_bit (x : Bits n) (i : Fin (n / t + 1)) (r : ℕ) :
    (poly K t x i).coeff r = 0 ∨ (poly K t x i).coeff r = 1 := by
  rw [coeff]
  rcases bit_cases (padded x (t * i.val + r)) with h | h <;> simp [h]
  omega

noncomputable def measure (t : ℕ) (z : Fin n → K) (j : Fin n) :
    Bits n →ₗ[ZMod 2] (Fin (n / t + 1) → K) where
  toFun x := encode (poly K t) z x j
  map_add' x y := by
    funext i
    have hh (r : ℕ) : padded (x + y) r = padded x r + padded y r := by
      unfold padded; split <;> simp
    simp [encode, poly, eval_finsetSum, hh, add_mul, sum_add_distrib]
  map_smul' c x := by
    funext i
    have hh (r : ℕ) : padded (c • x) r = c * padded x r := by
      unfold padded; split <;> simp
    simp only [encode, poly, eval_finsetSum, hh, Pi.smul_apply, RingHom.id_apply,
      eval_mul, eval_C, eval_pow, eval_X, map_mul]
    simp only [Algebra.smul_def, mul_sum, mul_assoc]

def block (t : ℕ) (j : Fin n) : Fin (n / t + 1) :=
  ⟨j.val / t, Nat.lt_succ_of_le (Nat.div_le_div_right j.isLt.le)⟩

theorem read (ht : 0 < t) (x : Bits n) (j : Fin n) :
    (poly K t x (block t j)).coeff (j.val % t) = algebraMap (ZMod 2) K (x j) := by
  rw [coeff, if_pos (Nat.mod_lt _ ht)]
  simp [block, Nat.div_add_mod, padded]

theorem budget {d c : ℕ} (hl : 1 ≤ l) (hd : l ^ 3 ≤ d) (hc : c ≤ d) :
    let t := d / l ^ 3
    let u := t + (c / l ^ 2 + 1)
    l * u + (l ^ 2 * u + u) ≤ c + 8 * (d / l) := by
  intro t u
  have ht : 1 ≤ t := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hd)
  have ha : l ^ 2 * t ≤ d / l := by
    rw [Nat.le_div_iff_mul_le hl]
    rw [mul_right_comm, ← pow_succ]
    exact Nat.mul_div_le _ _
  have hb : l * t ≤ d / l :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)) ha
  have hu : u ≤ t + c / l ^ 2 + t := by unfold u; omega
  have h₁ : l ^ 2 * u ≤ c + 2 * (d / l) := by
    refine le_trans (Nat.mul_le_mul_left _ hu) ?_
    rw [mul_add, mul_add]
    have := Nat.mul_div_le c (l ^ 2)
    omega
  have h₂ : l * u ≤ 3 * (d / l) := by
    refine le_trans (Nat.mul_le_mul_left _ hu) ?_
    rw [mul_add, mul_add]
    have hq : l * (c / l ^ 2) ≤ d / l := by
      rw [Nat.le_div_iff_mul_le hl, mul_right_comm, ← sq]
      exact (Nat.mul_div_le _ _).trans hc
    omega
  have h₃ : u ≤ l * u := Nat.le_mul_of_pos_left _ hl
  omega

theorem recover [Fintype K] [CharP K 2] [NeZero l] {z : Fin n → K}
    (hz : Function.Injective z) (cycle : ∀ x : K, x ^ (2 ^ l) = x)
    {d : ℕ} (hd : l ^ 3 ≤ d) (S D : Finset (Fin n)) (hc : D.card ≤ d)
    (hs : 2 * k + D.card + 8 * (d / l) ≤ S.card) :
    (fun x : Bits n => algebraMap (ZMod 2) K (∏ j ∈ D, x j)) ∈
      Recover l (encode (poly K (d / l ^ 3)) z) S k := by
  let t := d / l ^ 3
  let w := D.card / l ^ 2 + 1
  have hl := NeZero.pos l
  have ht : 0 < t := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hd)
  have hw : Fintype.card D ≤ Fintype.card (Fin (l ^ 2)) * w := by
    rw [Fintype.card_coe, Fintype.card_fin, mul_comm]
    exact ((Nat.div_lt_iff_lt_mul (by positivity : 0 < l ^ 2)).mp (Nat.lt_succ_self _)).le
  have ha : 2 * k + l * (t + w) + (Fintype.card (Fin (l ^ 2)) * (t + w) + (t + w)) ≤
      S.card := by
    rw [Fintype.card_fin]
    have := budget hl hd hc
    unfold t w
    omega
  have h := Projection.project ht (degree ht) (coeff_bit (K := K)) hz cycle ha hw
    (fun j : D => block t j.val) (fun j => j.val.val % t) (fun _ => Nat.mod_lt _ ht)
  have he : (fun x : Bits n => algebraMap (ZMod 2) K (∏ j ∈ D, x j)) =
      (fun x => ∏ j : D, (poly K t x (block t j.val)).coeff (j.val.val % t)) := by
    funext x
    simp only [read ht, map_prod]
    exact (prod_coe_sort D (fun j => algebraMap (ZMod 2) K (x j))).symm
  rw [he]
  exact h

end Raw

end Retrieval

end Part

/- Retrieval.Visible -/
section Part

/-! # From a row polynomial to a visible answer

Replace the entry from each used row by the observed entry, and multiply by the masked
address bit for each unused row. The resulting answer expands as a sum over error sets.
Agreement on small error sets makes their corresponding coefficients vanish.
-/

namespace Retrieval

open Finset

variable {J I K : Type} {l n w k : ℕ} [Field K] [CharP K 2] [Algebra (ZMod 2) K]

def gated (u : J → ZMod 2) (X B : Grid J I K) : Grid J I K :=
  fun j => B j + u j • X j

omit [CharP K 2] in
theorem rowMon_gate (u : J → ZMod 2) (X : Grid J I K) (U : Finset J)
    (a : J → Atom I l) :
    rowMon U a (fun j => u j • X j) = (∏ j ∈ U, u j) • rowMon U a X := by
  unfold rowMon
  rw [← prod_smul]
  refine prod_congr rfl fun j _ => ?_
  rcases bit_cases (u j) with h | h <;> simp [h]

section
variable [DecidableEq J]

theorem visible_monomial {S U : Finset J} (hu : U ⊆ S)
    (a : J → Atom I l) (u : J → ZMod 2) (X B : Grid J I K) :
    (∏ j ∈ S \ U, u j) • rowMon U a (gated u X B) =
      ∑ D ∈ S.powerset, (∏ j ∈ S \ D, u j) • diff (rowMon U a) D X B := by
  have he : gated u X B = B + (fun j => u j • X j) := rfl
  rw [he, rowMon_mul_prod, Finset.smul_sum]
  refine Eq.trans ?_ (sum_subset (powerset_mono.mpr hu) ?_)
  · refine sum_congr rfl fun D hD => ?_
    have hd := mem_powerset.mp hD
    have hdis : Disjoint (S \ U) (U \ D) :=
      disjoint_left.mpr fun _ hj hj' => (mem_sdiff.mp hj).2 (mem_sdiff.mp hj').1
    have heq : S \ D = S \ U ∪ U \ D := by
      ext j
      simp only [mem_sdiff, mem_union]
      by_cases hj : j ∈ U
      · simp [hj, hu hj]
      · simp [hj, show j ∉ D from fun h => hj (hd h)]
    rw [rowMon_gate, diff_rowMon, if_pos hd, mul_smul_comm, smul_smul, heq,
      prod_union hdis]
  · intro D _ hD
    rw [diff_rowMon, if_neg (fun h => hD (mem_powerset.mpr h)), smul_zero]

theorem visible_expansion {S : Finset J}
    {P : Grid J I K → K} (hp : P ∈ Free K I l S) :
    ∃ V : (J → ZMod 2) → Grid J I K → K, ∀ u X B,
      V u (gated u X B) =
        ∑ D ∈ S.powerset, (∏ j ∈ S \ D, u j) • diff P D X B := by
  induction hp using Submodule.span_induction with
  | mem P hP =>
      obtain ⟨U, hu, a, _, rfl⟩ := hP
      exact ⟨fun u V => (∏ j ∈ S \ U, u j) • rowMon U a V, visible_monomial hu a⟩
  | zero => exact ⟨fun _ _ => 0, by simp [diff]⟩
  | add P Q _ _ hp hq =>
      obtain ⟨V, hv⟩ := hp
      obtain ⟨W, hw⟩ := hq
      exact ⟨fun u X => V u X + W u X, by
        intro u X B
        simp only [hv, hw, diff_add, smul_add, sum_add_distrib]⟩
  | smul c P _ hp =>
      obtain ⟨V, hv⟩ := hp
      refine ⟨fun u X => c * V u X, fun u X B => ?_⟩
      dsimp only
      rw [hv, Finset.mul_sum]
      exact sum_congr rfl fun D _ => by rw [diff_smul, mul_smul_comm]

end

/-- All error coefficients on nonempty supports of size at most k vanish. -/
def Cancels (C : Fin n → Bits n →ₗ[ZMod 2] Bits w) (S D : Finset (Fin n)) (k : ℕ) :
    Prop :=
  ∃ V : Mask n w → ZMod 2, ∀ ρ : Mask n w, ∃ d : Finset (Fin n) → ZMod 2,
    d ∅ = ∏ j ∈ D, ρ.1 j ∧
    (∀ L ⊆ S, L.Nonempty → L.card ≤ k → d L = 0) ∧
    ∀ y, V (visible C y ρ) =
      ∑ L ∈ S.powerset, (∏ j ∈ S \ L, (ρ.1 j + y j)) * d L

theorem cancels_of_recover (C : Fin n → Bits n →ₗ[ZMod 2] Bits w)
    (F : Bits n → Grid (Fin n) I K) (e : (I → K) ≃ₗ[ZMod 2] Bits w)
    (he : ∀ x j, C j x = e (F x j)) (S D : Finset (Fin n))
    (hr : (fun x : Bits n => algebraMap (ZMod 2) K (∏ j ∈ D, x j)) ∈ Recover l F S k) :
    Cancels C S D k := by
  have hinj : Function.Injective (Algebra.linearMap (ZMod 2) K) :=
    (algebraMap (ZMod 2) K).injective
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr hinj)
  have left (a : ZMod 2) : π (algebraMap (ZMod 2) K a) = a :=
    DFunLike.congr_fun hπ a
  obtain ⟨P, hp, ha⟩ := hr
  obtain ⟨V, hv⟩ := visible_expansion hp
  refine ⟨fun τ => π (V τ.1 (fun j => e.symm (τ.2 j))), fun ρ => ?_⟩
  let B (j : Fin n) := e.symm (ρ.2 j)
  let c := algebraMap (ZMod 2) K (∏ j ∈ D, ρ.1 j)
  have he₀ : P (F ρ.1) = c := by
    simpa [c] using ha ρ.1 B ∅ (empty_subset _) (by simp)
  refine ⟨fun L => π (diff P L (F ρ.1) B), ?_, ?_, ?_⟩
  · dsimp only
    rw [diff_empty, he₀]; exact left _
  · intro L hl hn hk
    have hd := diff_of_agreement P (F ρ.1) B hn c fun U hu =>
      ha ρ.1 B U ((Finset.ssubset_iff_subset_ne.mp hu).1.trans hl)
        (le_trans (card_lt_card hu).le hk)
    dsimp only
    rw [hd, ha ρ.1 B L hl hk]
    exact (congrArg π (CharTwo.add_self_eq_zero c)).trans (map_zero π)
  · intro y
    have hgate : (fun j => e.symm ((visible C y ρ).2 j)) = gated (ρ.1 + y) (F ρ.1) B := by
      funext j
      simp [visible, gated, B, he]
    dsimp only
    rw [hgate]
    change π (V (ρ.1 + y) (gated (ρ.1 + y) (F ρ.1) B)) = _
    rw [hv, map_sum]
    exact sum_congr rfl fun L _ => by simp only [Pi.add_apply, map_smul, smul_eq_mul]

end Retrieval

end Part

/- Retrieval.Degree -/
section Part

/-! # Binary degree and a single reduction step

We use the span of square-free monomials as the degree filtration. After replacing the
input by its masked version plus its mask, we express the high-degree terms using visible data.
Only the coefficients of sufficiently large error supports remain.
-/

namespace Retrieval

open Finset

abbrev Row (n : ℕ) := Bits n → ZMod 2
abbrev Measurements (n w : ℕ) := Fin n → Bits n →ₗ[ZMod 2] Bits w

def degree (n d : ℕ) : Submodule (ZMod 2) (Row n) :=
  Submodule.span (ZMod 2) {f | ∃ S : Finset (Fin n),
    S.card ≤ d ∧ f = fun y => ∏ i ∈ S, y i}

variable {n d b w : ℕ} {C : Measurements n w}

theorem degree_monomial (S : Finset (Fin n)) (h : S.card ≤ d) (c : ZMod 2) :
    (fun y : Bits n => (∏ i ∈ S, y i) * c) ∈ degree n d := by
  have hm : (fun y : Bits n => ∏ i ∈ S, y i) ∈ degree n d :=
    Submodule.subset_span ⟨S, h, rfl⟩
  have he : (fun y : Bits n => (∏ i ∈ S, y i) * c) =
      c • fun y : Bits n => ∏ i ∈ S, y i := by
    funext y
    exact mul_comm _ _
  rw [he]
  exact Submodule.smul_mem _ _ hm

theorem degree_masked (S : Finset (Fin n)) (h : S.card ≤ d) (x : Bits n) (c : ZMod 2) :
    (fun y => (∏ i ∈ S, (x i + y i)) * c) ∈ degree n d := by
  have he : (fun y : Bits n => (∏ i ∈ S, (x i + y i)) * c) =
      ∑ D ∈ S.powerset, (fun y : Bits n => (∏ i ∈ D, y i) * ((∏ i ∈ S \ D, x i) * c)) := by
    funext y
    rw [Finset.sum_apply]
    have hprod : ∏ i ∈ S, (x i + y i) = ∏ i ∈ S, (y i + x i) :=
      prod_congr rfl fun _ _ => add_comm _ _
    rw [hprod, prod_add, sum_mul]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [he]
  exact Submodule.sum_mem _ (fun D hd =>
    degree_monomial D ((card_le_card (mem_powerset.mp hd)).trans h) _)

theorem degree_self (f : Row n) : f ∈ degree n n := by
  let c (x : Bits n) (i : Fin n) : ZMod 2 := 1 + x i
  have he : f = ∑ x, (fun y : Bits n => (∏ i, (c x i + y i)) * f x) := by
    funext y
    rw [Finset.sum_apply, sum_eq_single_of_mem y (mem_univ _)]
    · simp [c, add_assoc, CharTwo.add_self_eq_zero]
    · intro x _ hne
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra! h
        exact hne (funext h)
      have h : ∀ a b : ZMod 2, a ≠ b → 1 + a + b = 0 := by decide
      rw [prod_eq_zero (mem_univ i) (h _ _ hi), zero_mul]
  exact he.symm ▸ Submodule.sum_mem _ (fun x _ => degree_masked univ (by simp) (c x) (f x))

theorem degree_zero {f : Row n} (h : f ∈ degree n 0) (x y : Bits n) : f x = f y := by
  induction h using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨S, hs, rfl⟩ := hf
      rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)]
      simp
  | zero => rfl
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul _ _ _ ha => simp [ha]

/-- A function of the masks and address can be removed up to degree b if there is a
function of the visible pair that cancels all higher-degree terms. -/
def Removable (C : Measurements n w) (b : ℕ) :
    Submodule (ZMod 2) (Mask n w → Row n) where
  carrier := {g | ∃ V : Mask n w → ZMod 2, ∀ ρ,
    (fun y => g ρ y + V (visible C y ρ)) ∈ degree n b}
  zero_mem' := ⟨0, fun _ => by
    simp only [Pi.zero_apply, add_zero]
    exact (degree n b).zero_mem⟩
  add_mem' := by
    rintro g h ⟨V, hv⟩ ⟨W, hw⟩
    refine ⟨V + W, fun ρ => ?_⟩
    have he : (fun y => (g + h) ρ y + (V + W) (visible C y ρ)) =
        (fun y => g ρ y + V (visible C y ρ)) + (fun y => h ρ y + W (visible C y ρ)) := by
      funext y
      simp only [Pi.add_apply]
      ring
    rw [he]
    exact Submodule.add_mem _ (hv _) (hw _)
  smul_mem' := by
    rintro c g ⟨V, hv⟩
    refine ⟨c • V, fun ρ => ?_⟩
    have he : (fun y => (c • g) ρ y + (c • V) (visible C y ρ)) =
        c • fun y => g ρ y + V (visible C y ρ) := by
      funext y
      simp [mul_add]
    rw [he]
    exact Submodule.smul_mem _ _ (hv _)

theorem removable_high {S D : Finset (Fin n)} (h : Cancels C S D (S.card - b - 1)) :
    (fun ρ : Mask n w => fun y : Bits n => (∏ j ∈ S, (ρ.1 j + y j)) * ∏ j ∈ D, ρ.1 j) ∈
      Removable C b := by
  obtain ⟨V, hv⟩ := h
  refine ⟨V, fun ρ => ?_⟩
  obtain ⟨δ, h₀, hδ, he⟩ := hv ρ
  let F (L : Finset (Fin n)) (y : Bits n) := (∏ j ∈ S \ L, (ρ.1 j + y j)) * δ L
  have hsum : (fun y : Bits n => (∏ j ∈ S, (ρ.1 j + y j)) * (∏ j ∈ D, ρ.1 j) +
      V (visible C y ρ)) = ∑ L ∈ S.powerset.erase ∅, F L := by
    funext y
    rw [Finset.sum_apply, he, ← add_sum_erase _ _ (mem_powerset.mpr (empty_subset S)),
      h₀, sdiff_empty, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  rw [hsum]
  refine Submodule.sum_mem _ fun L hl => ?_
  obtain ⟨hne, hl⟩ := mem_erase.mp hl
  have hs := mem_powerset.mp hl
  by_cases hk : L.card ≤ S.card - b - 1
  · have hz : F L = 0 := by
      funext y; simp [F, hδ L hs (nonempty_iff_ne_empty.mpr hne) hk]
    rw [hz]; exact Submodule.zero_mem _
  · exact degree_masked _ (by rw [card_sdiff_of_subset hs]; omega) _ _

def Supports (C : Measurements n w) (d b : ℕ) : Prop :=
  ∀ S D : Finset (Fin n), S.card + D.card ≤ d → b < S.card → Cancels C S D (S.card - b - 1)

theorem removable_monomial (hs : Supports C d b) (M : Finset (Fin n)) (hm : M.card ≤ d) :
    (fun _ : Mask n w => fun y : Bits n => ∏ i ∈ M, y i) ∈ Removable C b := by
  let term (S : Finset (Fin n)) (ρ : Mask n w) (y : Bits n) :=
    (∏ j ∈ S, (ρ.1 j + y j)) * ∏ j ∈ M \ S, ρ.1 j
  have he : (fun _ : Mask n w => fun y : Bits n => ∏ i ∈ M, y i) =
      ∑ S ∈ M.powerset, term S := by
    funext ρ y
    rw [Finset.sum_apply, Finset.sum_apply]
    unfold term
    rw [← prod_add]
    exact prod_congr rfl fun j _ => by
      rw [add_comm (ρ.1 j), add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [he]
  refine Submodule.sum_mem _ fun S hS => ?_
  by_cases hb : b < S.card
  · have hs' := mem_powerset.mp hS
    exact removable_high (hs S (M \ S) (by
      have := card_le_card hs'; rw [card_sdiff_of_subset hs']; omega) hb)
  · refine ⟨0, fun ρ => ?_⟩
    simp only [Pi.zero_apply, add_zero]
    exact degree_masked _ (le_of_not_gt hb) _ _

theorem step (hs : Supports C d b) {g : Row n} (hg : g ∈ degree n d) :
    ∃ V : Mask n w → ZMod 2, ∀ ρ,
      (fun y => g y + V (visible C y ρ)) ∈ degree n b := by
  suffices hh : (fun _ : Mask n w => g) ∈ Removable C b from hh
  induction hg using Submodule.span_induction with
  | mem g h =>
      obtain ⟨M, hm, rfl⟩ := h
      exact removable_monomial hs M hm
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => exact Submodule.smul_mem _ c ha

end Retrieval

end Part

/- Retrieval.Repeated -/
section Part

/-! # Repeating the uncompressed mask at small degrees

When the degree cap is small, every row may hold all the bits. In this case a detector
uses one auxiliary row per prescribed error, and no overhead is needed for interpolation.
-/

namespace Retrieval

open Finset

def repetition (J I : Type) (x : I → ZMod 2) : Grid J I (ZMod 2) := fun _ => x

namespace Repeated

variable {J I : Type} [DecidableEq J]

theorem clean [Fintype I] [Nonempty I] :
    Clean 1 (repetition J I) (Fintype.card I) := by
  classical
  have hr : Readable 1 0 (repetition J I) id := by
    intro i S hs
    obtain ⟨j, hj⟩ := card_pos.mp hs
    refine ⟨fun r X => if r = j then X r i else 0, ?_, ?_⟩
    · intro r _
      by_cases h : r = j
      · subst r
        simp only [↓reduceIte]
        exact Free.entry (mem_singleton_self j) _
      · simp [h]; exact Submodule.zero_mem _
    · intro x
      simp [repetition, hj]
  simpa using clean_from_bits Function.injective_id (fun x i => bit_cases (x i)) hr

theorem single {D U : Finset J} (hd : D ⊆ U) (hu : U.card = 2 * D.card)
    (a : J → Atom I 1) (c : J) (hc : ∀ j ∈ D, j = c) :
    ∃ P, Detector (repetition J I) D U a P := by
  rcases D.eq_empty_or_nonempty with hD | ⟨j, hj⟩
  · subst D
    have := card_eq_zero.mp (show U.card = 0 by simpa using hu)
    subst U
    exact ⟨_, Detector.empty _ _⟩
  have he : D = {c} := by
    ext i
    rw [mem_singleton]
    exact ⟨hc i, fun hi => by rw [hi, ← hc j hj]; exact hj⟩
  subst D
  simp only [card_singleton, mul_one] at hu
  have hcu := hd (mem_singleton_self _)
  have he' : (U.erase c).card = 1 := by rw [card_erase_of_mem hcu, hu]
  obtain ⟨j', hj'⟩ := card_pos.mp (show 0 < (U.erase c).card by omega)
  obtain ⟨hne, hjU⟩ := mem_erase.mp hj'
  let P (X : Grid J I (ZMod 2)) := readAtom (a c) (X c) + readAtom (a c) (X j')
  have hp : P ∈ Rows (ZMod 2) U (pins {c} a) := by
    exact Submodule.add_mem _ (Rows.atom hcu _ (fun _ => rfl))
      (Rows.atom hjU _ (fun h => (hne (mem_singleton.mp h)).elim))
  refine ⟨P, hd, hp, ?_, ?_⟩
  · intro x E
    simp [P, repetition, keep, hne, readAtom_add, rowMon, add_right_comm,
      CharTwo.add_self_eq_zero]
  · intro x E L hn
    rw [card_singleton]
    by_contra! h
    have hz := card_eq_zero.mp (show (L ∩ U).card = 0 by omega)
    have hL : ∀ i ∈ U, i ∉ L := by
      intro i hi h'
      have := mem_inter.mpr ⟨h', hi⟩
      rw [hz] at this
      exact notMem_empty _ this
    apply hn
    simp [P, repetition, keep, hL _ hcu, hL _ hjU, CharTwo.add_self_eq_zero]

theorem detects [Fintype J] : Detects 1 (repetition J I) 0 := by
  simpa using detectors_by_color (C := repetition J I) (l := 1) 0
    (fun j _ => j) (fun _ _ hd hu => single hd (by simpa using hu))

theorem recover [Fintype J] [Nonempty J] (S D : Finset J) {k : ℕ}
    (hs : 2 * k + D.card ≤ S.card) :
    (fun x : J → ZMod 2 => ∏ i ∈ D, x i) ∈ Recover 1 (repetition J J) S k := by
  rcases D.eq_empty_or_nonempty with hD | hD
  · subst D
    exact ⟨_, Rows.const 1, by intro γ E L _ _; simp⟩
  let _ : Nonempty D := ⟨⟨hD.choose, hD.choose_spec⟩⟩
  let G (x : D → ZMod 2) := ∏ d, x d
  let f (x : J → ZMod 2) (d : D) := x d
  have h : G ∈ Recover 1 (repetition J D) S k :=
    robust (fun b => by revert b; decide) clean detects (by simpa using hs) G
  have he : (fun x : J → ZMod 2 => ∏ i ∈ D, x i) = G ∘ f :=
    funext fun x => (prod_coe_sort D x).symm
  rw [he]
  refine Recover.mix h f univ (fun _ i j => if i = j then 1 else 0)
    (fun j : D => j.val) ?_
  intro x
  funext j i
  simp [repetition, mix, f]

end Repeated

end Retrieval

end Part

/- Retrieval.Step -/
section Part

/-! # Choosing the measurements at each degree

At a large degree cap d we evaluate polynomials over an extension of degree l. This
uses one field element per block of ⌊d/l³⌋ input bits. For smaller caps we transmit
the uncompressed mask and halve the degree without rounding up.
-/

namespace Retrieval

open Finset

def reduce (l d : ℕ) : ℕ :=
  if l ^ 3 ≤ d then d / 2 + 4 * (d / l) else d / 2

def widthAt (n l d : ℕ) : ℕ :=
  if l ^ 3 ≤ d then (n / (d / l ^ 3) + 1) * l else n

theorem projected_available {n l d : ℕ} (hl : 1 ≤ l) (hn : n ≤ 2 ^ l) (hd : l ^ 3 ≤ d) :
    ∃ C : Measurements n ((n / (d / l ^ 3) + 1) * l), Supports C d (d / 2 + 4 * (d / l)) := by
  let _ : NeZero l := ⟨by omega⟩
  let K := GaloisField 2 l
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = 2 ^ l := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 l (by omega)
  have cycle (x : K) : x ^ (2 ^ l) = x := by rw [← hc]; exact FiniteField.pow_card x
  obtain ⟨z⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card K by simpa [hc] using hn)
  let t := d / l ^ 3
  let e : (Fin (n / t + 1) → K) ≃ₗ[ZMod 2] Bits ((n / t + 1) * l) :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_pi_fintype, Module.finrank_fin_fun]
      simp [K, GaloisField.finrank 2 (show l ≠ 0 by omega)])
  let C : Measurements n ((n / t + 1) * l) :=
    fun j => e.toLinearMap.comp (Raw.measure t z j)
  refine ⟨C, fun S D hm hb => ?_⟩
  exact cancels_of_recover C (encode (Raw.poly K t) z) e (fun _ _ => rfl) S D
    (Raw.recover z.injective cycle hd S D (by omega) (by omega))

theorem repeated_available (n d : ℕ) :
    ∃ C : Measurements n n, Supports C d (d / 2) := by
  let C : Measurements n n := fun _ => LinearMap.id
  refine ⟨C, fun S D hm hb => ?_⟩
  have : S.card ≤ n := by simpa using card_le_univ S
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact cancels_of_recover C (repetition (Fin n) (Fin n)) (LinearEquiv.refl _ _)
    (fun _ _ => rfl) S D (Repeated.recover S D (by omega))

theorem available {n l : ℕ} (hl : 1 ≤ l) (hn : n ≤ 2 ^ l) (d : ℕ) :
    ∃ C : Measurements n (widthAt n l d), Supports C d (reduce l d) := by
  unfold widthAt reduce
  by_cases h : l ^ 3 ≤ d
  · rw [if_pos h, if_pos h]
    exact projected_available hl hn h
  · rw [if_neg h, if_neg h]
    exact repeated_available n d

end Retrieval

end Part

/- Retrieval.Schedule -/
section Part

/-! # The chain length and width

Choose the extension degree proportional to the logarithm of the address length. The
relative overhead per step is then small enough for all the steps together to cost at
most one extra halving. We prove the estimate over natural numbers by a linear weight
that decreases at each step.
-/

namespace Retrieval.Schedule

noncomputable def cap (n l : ℕ) : ℕ → ℕ
  | 0 => n
  | j + 1 => reduce l (cap n l j)

def rounds (n : ℕ) : ℕ := Nat.log 2 (n + 1) + 1

def extDegree (n : ℕ) : ℕ := 16 * rounds n

def widthConst : ℕ := 2 * 32 ^ 4

variable {n l d j r : ℕ}

theorem reduce_lower (l d : ℕ) : d / 2 ≤ reduce l d := by
  unfold reduce; split <;> omega

theorem reduce_upper (l d : ℕ) : 2 * l * reduce l d ≤ (l + 8) * d := by
  have hh := Nat.mul_le_mul_left l (Nat.mul_div_le d 2)
  have he := Nat.mul_div_le d l
  unfold reduce
  split <;> nlinarith

theorem cap_lower (n l j : ℕ) : n < (cap n l j + 1) * 2 ^ j := by
  induction j with
  | zero => simp [cap]
  | succ j ih =>
      have : cap n l j + 1 ≤ (reduce l (cap n l j) + 1) * 2 := by
        have := reduce_lower l (cap n l j)
        omega
      rw [cap, pow_succ, mul_comm (2 ^ j), ← mul_assoc]
      exact ih.trans_le (Nat.mul_le_mul_right _ this)

theorem width_bound (hl : 1 ≤ l) (hd : n < (d + 1) * 2 ^ j) :
    widthAt n l d ≤ 2 * 2 ^ j * l ^ 4 := by
  unfold widthAt
  split
  next h =>
    let t := d / l ^ 3
    have ht : 1 ≤ t := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using h)
    have h₁ : d + 1 ≤ (2 * t) * l ^ 3 := by
      have hh : d + 1 ≤ (t + 1) * l ^ 3 :=
        (Nat.div_lt_iff_lt_mul (by positivity : 0 < l ^ 3)).mp (Nat.lt_succ_self _)
      exact hh.trans (Nat.mul_le_mul_right _ (by omega))
    have h₂ : n / t + 1 ≤ 2 * 2 ^ j * l ^ 3 := by
      apply (Nat.div_lt_iff_lt_mul ht).mpr
      exact hd.trans_le ((Nat.mul_le_mul_right _ h₁).trans (le_of_eq (by ring)))
    exact (Nat.mul_le_mul_right _ h₂).trans (le_of_eq (by ring))
  next h =>
    have h₁ : d + 1 ≤ l ^ 4 := by
      rw [pow_succ]
      exact (lt_of_not_ge h).trans_le (Nat.le_mul_of_pos_right _ hl)
    exact hd.le.trans ((Nat.mul_le_mul_right _ h₁).trans (by nlinarith))

theorem cap_upper (n r j : ℕ) (hj : j ≤ r) :
    (2 * r - j) * 2 ^ j * cap n (16 * r) j ≤ 2 * r * n := by
  induction j with
  | zero => simp [cap]
  | succ j ih =>
      let l := 16 * r
      let d := cap n l j
      let a := 2 * r - (j + 1)
      have hl : 0 < l := by unfold l; omega
      have ha : a * (l + 8) ≤ (2 * r - j) * l := by
        have hu : a + 1 = 2 * r - j := by unfold a; omega
        rw [← hu, add_mul, mul_add]
        unfold a l
        omega
      apply Nat.le_of_mul_le_mul_left _ hl
      rw [cap, pow_succ]
      calc
        _ = a * 2 ^ j * (2 * l * reduce l d) := by change l * (a * _ * reduce l d) = _; ring
        _ ≤ a * 2 ^ j * ((l + 8) * d) := Nat.mul_le_mul_left _ (reduce_upper l d)
        _ = a * (l + 8) * (2 ^ j * d) := by ring
        _ ≤ (2 * r - j) * l * (2 ^ j * d) := Nat.mul_le_mul_right _ ha
        _ = l * ((2 * r - j) * 2 ^ j * d) := by ring
        _ ≤ l * (2 * r * n) := Nat.mul_le_mul_left _ (ih (by omega))

theorem rounds_pos (n : ℕ) : 1 ≤ rounds n := Nat.succ_pos _

theorem field_large (n : ℕ) : n < 2 ^ rounds n :=
  lt_trans (Nat.lt_succ_self n) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1))

theorem last_cap (n : ℕ) : cap n (extDegree n) (rounds n + 1) = 0 := by
  let r := rounds n
  have hr : 1 ≤ r := rounds_pos n
  have hh := cap_upper n r r le_rfl
  rw [show 2 * r - r = r by omega, mul_assoc] at hh
  have hd : 2 ^ r * cap n (16 * r) r ≤ 2 * n :=
    Nat.le_of_mul_le_mul_left (hh.trans (le_of_eq (by ring))) hr
  have h₁ : cap n (16 * r) r < 2 := by
    have := field_large n
    exact lt_of_mul_lt_mul_left (hd.trans_lt (by unfold r; omega)) (Nat.zero_le _)
  have h₂ : 2 ≤ (16 * r) ^ 3 :=
    le_trans (by omega : 2 ≤ 16 * r) (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  change reduce (16 * r) (cap n (16 * r) r) = 0
  unfold reduce
  rw [if_neg (by omega)]
  omega

theorem extDegree_pos (n : ℕ) : 1 ≤ extDegree n := by
  unfold extDegree
  have := rounds_pos n
  omega

theorem extDegree_large (n : ℕ) : n ≤ 2 ^ extDegree n :=
  (field_large n).le.trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)))

theorem width (n j : ℕ) :
    widthAt n (extDegree n) (cap n (extDegree n) j) ≤
      widthConst * 2 ^ j * Nat.log 2 (n + 2) ^ 4 := by
  have h : extDegree n ≤ 32 * Nat.log 2 (n + 2) := by
    have hh := Nat.log_mono_right (b := 2) (show n + 1 ≤ n + 2 by omega)
    have hp := Nat.log_pos (by decide : 1 < 2) (show 2 ≤ n + 2 by omega)
    unfold extDegree rounds
    omega
  refine (width_bound (extDegree_pos n) (cap_lower n _ j)).trans ?_
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 4)).trans ?_
  unfold widthConst
  exact le_of_eq (by ring)

end Retrieval.Schedule

end Part

/- Retrieval.Chain -/
section Part

/-! # Retrieval by telescoping the degree reductions

The answer at stage j is a function of its visible block and the residual computed
from earlier raw blocks. When the degree reaches zero, the next answer gives the
constant residual. Any remaining roles return zero.
-/

namespace Retrieval

open Finset

namespace Build

variable {n m c : ℕ} {w : ℕ → ℕ}

noncomputable def answer {a : ℕ} (C : Measurements n a) (b : ℕ) (g : Row n) :
    Mask n a → ZMod 2 := by
  classical
  exact if h : ∃ V : Mask n a → ZMod 2, ∀ ρ,
    (fun y => g y + V (visible C y ρ)) ∈ degree n b then h.choose else 0

theorem answer_degree {a b d : ℕ} {C : Measurements n a} (hs : Supports C d b)
    {g : Row n} (hg : g ∈ degree n d) (ρ : Mask n a) :
    (fun y => g y + answer C b g (visible C y ρ)) ∈ degree n b := by
  have h := step hs hg
  rw [answer, dif_pos h]
  exact h.choose_spec ρ

variable (C : (j : ℕ) → Measurements n (w j)) (d : ℕ → ℕ)

noncomputable def residual (f : Row n) (ρ : Tape n w) : ℕ → Row n
  | 0 => f
  | j + 1 => fun y =>
    residual f ρ j y + answer (C j) (d (j + 1)) (residual f ρ j) (visible (C j) y (ρ j))

theorem residual_degree (h₀ : d 0 = n) (hs : ∀ j, Supports (C j) (d j) (d (j + 1)))
    (f : Row n) (ρ : Tape n w) (j : ℕ) : residual C d f ρ j ∈ degree n (d j) := by
  induction j with
  | zero => rw [residual, h₀]; exact degree_self f
  | succ j ih => rw [residual]; exact answer_degree (hs j) ih (ρ j)

theorem residual_eq (f : Row n) {ρ ρ' : Tape n w} {j : ℕ} (h : ∀ i < j, ρ i = ρ' i) :
    residual C d f ρ j = residual C d f ρ' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [residual, residual, ih (fun i hi => h i (by omega)), h j (by omega)]

variable (last : ℕ)

noncomputable def output (f : Row n) (j : ℕ) (ρ : Tape n w) : ZMod 2 :=
  if j < last then answer (C j) (d (j + 1)) (residual C d f ρ j) (ρ j)
  else if j = last then residual C d f ρ j 0 else 0

theorem output_eq (f : Row n) (j : ℕ) (ρ ρ' : Tape n w) (h : ∀ i ≤ j, ρ i = ρ' i) :
    output C d last f j ρ = output C d last f j ρ' := by
  unfold output
  rw [residual_eq C d f (fun i hi => h i hi.le), h j le_rfl]

theorem output_at (f : Row n) (y : Bits n) (ρ : Tape n w) (j : ℕ) :
    output C d last f j (Function.update ρ j (visible (C j) y (ρ j))) =
      if j < last then answer (C j) (d (j + 1)) (residual C d f ρ j) (visible (C j) y (ρ j))
      else if j = last then residual C d f ρ j 0 else 0 := by
  unfold output
  rw [residual_eq C d f (ρ' := ρ) (j := j) (fun i hi => Function.update_of_ne hi.ne _ _),
    Function.update_self]

theorem output_sum (h₀ : d 0 = n) (hs : ∀ j, Supports (C j) (d j) (d (j + 1)))
    (hl : d last = 0) (hm : last + 1 ≤ m) (f : Row n) (y : Bits n) (ρ : Tape n w) :
    (∑ j ∈ range m, output C d last f j (Function.update ρ j (visible (C j) y (ρ j)))) =
      f y := by
  let a (j : ℕ) := output C d last f j (Function.update ρ j (visible (C j) y (ρ j)))
  have partial_sum (j : ℕ) (hj : j ≤ last) :
      (∑ i ∈ range j, a i) + residual C d f ρ j y = f y := by
    induction j with
    | zero => simp [residual]
    | succ j ih =>
        rw [sum_range_succ, residual]
        change (∑ i ∈ range j, a i) + output C d last f j _ + _ = _
        rw [output_at, if_pos (show j < last by omega), add_assoc, add_left_comm
          (answer _ _ _ _), CharTwo.add_self_eq_zero, add_zero]
        exact ih (by omega)
  have hc := residual_degree C d h₀ hs f ρ last
  rw [hl] at hc
  change (∑ j ∈ range m, a j) = f y
  have hz : ∀ i ∈ range m, i ∉ range (last + 1) → a i = 0 := by
    intro i _ hi
    have := mt mem_range.mpr hi
    unfold a
    rw [output_at, if_neg (by omega), if_neg (by omega)]
  rw [← sum_subset (range_mono hm) hz, sum_range_succ]
  change (∑ j ∈ range last, a j) + output C d last f last _ = _
  rw [output_at, if_neg (Nat.lt_irrefl _), if_pos rfl, degree_zero hc 0 y]
  exact partial_sum last le_rfl

theorem assemble (h₀ : d 0 = n) (hs : ∀ j, Supports (C j) (d j) (d (j + 1)))
    (hl : d last = 0) (hm : last + 1 ≤ m)
    (hw : ∀ j, w j ≤ c * 2 ^ j * Nat.log 2 (n + 2) ^ 4) :
    Nonempty (Chain n m c) :=
  ⟨{ w := w
     C := C
     A := output C d last
     width := hw
     «prefix» := output_eq C d last
     sum := output_sum C d last h₀ hs hl hm }⟩

end Build

open Schedule

theorem chain (n m : ℕ) (hm : Nat.log 2 (n + 1) + 3 ≤ m) :
    Nonempty (Chain n m widthConst) := by
  let l := extDegree n
  let d := cap n l
  let w (j : ℕ) := widthAt n l (d j)
  have hs (j : ℕ) : ∃ C : Measurements n (w j), Supports C (d j) (d (j + 1)) :=
    available (extDegree_pos n) (extDegree_large n) (d j)
  choose C hC using hs
  exact Build.assemble C d (rounds n + 1) rfl hC (last_cap n) hm (width n)

theorem short_chain :
    ∃ c : ℕ, ∀ n m, Nat.log 2 (n + 1) + 3 ≤ m → Nonempty (Chain n m c) :=
  ⟨widthConst, chain⟩

theorem exists_chain :
    ∃ c : ℕ, ∀ n m, Nat.log 2 (n + 1) + c ≤ m → Nonempty (Chain n m c) := by
  refine ⟨widthConst, fun n m hm => chain n m ?_⟩
  have : 3 ≤ widthConst := by decide
  omega

end Retrieval

end Part

/- Bridge.Construction -/
section Part

/-!
# The conditional bit protocol for a staged schedule

The tree estimates, rate inequalities and simple size constraints
suffice for every predicate. All constants in the final bit counts are
uniform over the address length, schedule, predicate and Alice's type.
-/

noncomputable section
namespace Bridge
open Disclosure Finset Staged
open scoped Classical BigOperators

theorem staged (B K t : ℕ) (C power : ℝ) (hB : 32 ≤ B)
    (hp : power ∈ Set.Ioc (1:ℝ) 2) :
    ∃ A : ℕ, ∀ (n S : ℕ) (ss : Seq) (P : Plan t) (r η : ℝ),
      (∀ s ∈ ss, 1 ≤ s.len ∧ s.len ≤ B ∧ 1 ≤ s.ar ∧ s.ar ≤ B) →
      Nat.log 2 (n+1) + 3 ≤ span ss + 32 + 1 →
      span ss ≤ K * Nat.log 2 (n+2) →
      leaves ss * 2 ^ span ss ≤ S →
      Nat.log 2 (n+2) ≤ S →
      S ≤ 2 ^ (K * Nat.log 2 (n+2)) →
      Bounds (model P ss) C η →
      Privacy (model P ss) C power r depth (fun u => C / (scale u : ℝ)) →
      (S:ℝ) * (r^2 * (2*(C+1))) ≤ (1/5000:ℝ)^2/2 →
      1000 ≤ (S:ℝ) * r * η →
      ∀ (X : Type) (f : X → CDS.Input n → Bool),
      ∃ (R a b : ℕ) (q : CDS.BitProtocol X n R a b),
        q.ConditionalErrors f (1/100) ∧ a ≤ A*S ∧
        a+b+R ≤ A*(n+1)*(Nat.log 2 (n+2))^(2*t+5)*S := by
  obtain ⟨c,hc⟩ := Retrieval.short_chain
  obtain ⟨D,hD⟩ := seed_length K C hp.1
  let G := 2 ^ (1+B) * 2 * (K+1)
  refine ⟨Cost.combined C B G D c t, ?_⟩
  intro n S ss P r η h hlen hs hv hl hS hP hpriv ht hhit X f
  change Stages.Regular B ss at h
  change Stages.volume ss ≤ S at hv
  let L := levels n
  have hL : 1 ≤ L := Nat.log_pos (by decide) (by omega)
  obtain ⟨H,ε,he,he',ha⟩ := hD L S hL hS
  have hb := Stages.batch_valid h hP.one_le hv he he' ha
  obtain ⟨tree,_,hloc,hstage⟩ := Stages.layout P hB h
  rw [← Stages.roles_eq] at hlen
  obtain ⟨a⟩ := hc n (Stages.roles ss + 1) hlen
  let b := Stages.batches ss S
  let k := D * L
  rw [← Fintype.card_fin S] at ht hhit
  obtain ⟨data⟩ := experiment b hP hpriv hb ht hhit (tree.message_card a b k)
    (Stages.words_card hB h hv) (tree.access a b hloc) f
  obtain ⟨q,hq⟩ := bit_protocol data
  refine ⟨_,_,_,q,hq,?_⟩
  have hg : (∑ u, b.groups u * Stages.weight B u) ≤ G * L * S :=
    Stages.weighted_groups h hv hL hs
  have hu : controlBits b k ≤ G * L * S * (D*L) + S := by
    refine le_trans (control_bound b (Stages.weight B)
      (fun _ => one_le_pow₀ (by decide)) k) ?_
    rw [Fintype.card_fin]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hg) _
  have hm := tree.message_bound a b (Stages.weight B)
    (fun u i => Nat.pow_le_pow_right (by decide) (hstage u i)) k
  rw [Fintype.card_fin] at hm ⊢
  exact Cost.total hL hl hu (Cost.alice_le C B hL hl hu) (Cost.bob_le hL hg hm)

end Bridge

end

end Part

/- Bridge.Rates -/
section Part

/-!
# Number of slots and pulse probability

For a fixed lower bound η on the hit probability set the pulse rate to
η/U^128. Rounding the slot count up by less than one leaves a factor of
U to dominate the growth U^127 in the inverse estimate.
-/

noncomputable section
namespace Bridge.Rates
open Disclosure Finset Staged
open scoped Classical BigOperators

theorem choose (C : ℝ) (hc : 1 ≤ C) :
    ∃ (U : ℝ) (A : ℕ), U = 1000000000000 * C ∧ 1 ≤ U ∧ ∀ η : ℝ, η ∈ Set.Ioc (0:ℝ) (1/2) →
      ∃ (S : ℕ) (r : ℝ), S = ⌈2000 * U^128 / η^2⌉₊ ∧ r = η / U^128 ∧
        r ∈ Set.Ioc (0:ℝ) (1/2) ∧ η ≤ U^128 * r ∧
        (S:ℝ) * (r^2 * (2*(C*U^127+1))) ≤ (1/5000:ℝ)^2/2 ∧
        1000 ≤ (S:ℝ) * r * η ∧ 1 ≤ (S:ℝ) * η^2 ∧ (S:ℝ) * η^2 ≤ A := by
  let U := 1000000000000 * C
  have hU : 1 ≤ U := by unfold U; linarith
  have hu : 0 < U := by linarith
  have h1 : 1 ≤ U^128 := one_le_pow₀ hU
  have hc' : 1 ≤ C * U^127 := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hU)
  obtain ⟨A,hA⟩ := exists_nat_gt (2001 * U^128)
  refine ⟨U, A, rfl, hU, fun η hη => ?_⟩
  have h0 := hη.1
  have h2 := hη.2
  let S := ⌈2000 * U^128 / η^2⌉₊
  have hs : 2000 * U^128 ≤ (S:ℝ)*η^2 := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hs' : (S:ℝ)*η^2 ≤ 2001 * U^128 := by
    have hh : (S:ℝ) < 2000 * U^128 / η^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have ht := (lt_div_iff₀ (by positivity : 0 < η^2)).mp (sub_lt_iff_lt_add.mpr hh)
    nlinarith
  refine ⟨S, η / U^128, rfl, rfl, ⟨by positivity, (div_le_self h0.le h1).trans h2⟩, ?_, ?_, ?_,
    by linarith, hs'.trans hA.le⟩
  · rw [mul_div_cancel₀ _ (by positivity)]
  · calc
      _ = ((S:ℝ)*η^2) * (2*(C*U^127+1)) / (U^128)^2 := by rw [div_pow]; ring
      _ ≤ (2001 * U^128) * (2*(2*(C*U^127))) / (U^128)^2 := by
        have h : C*U^127+1 ≤ 2*(C*U^127) := by linarith
        have : 0 ≤ C := by linarith
        gcongr
      _ = 8004 * C / U := by field_simp; ring
      _ ≤ _ := by
        rw [div_le_iff₀ hu]
        unfold U
        linarith
  · rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith

theorem slots {M Q S A : ℕ} (hm : 0 < M) (hq : 0 < Q) (hroom : M^3 ≤ Q)
    (hs : 1 ≤ (S:ℝ) * ((M:ℝ) / Q / 2^40)^2)
    (hs' : (S:ℝ) * ((M:ℝ) / Q / 2^40)^2 ≤ A) :
    M * Q ≤ S ∧ S * M^2 ≤ (A * 2^80) * Q^2 := by
  have hqr : (0:ℝ) < Q := by exact_mod_cast hq
  have he : (S:ℝ) * ((M:ℝ) / Q / 2^40)^2 = (S:ℝ) * M^2 / (2^80 * (Q:ℝ)^2) := by
    rw [div_pow, div_pow]
    ring
  rw [he, le_div_iff₀ (by positivity), one_mul] at hs
  rw [he, div_le_iff₀ (by positivity), ← mul_assoc] at hs'
  refine ⟨?_, by exact_mod_cast hs'⟩
  have hi : Q^2 ≤ S*M^2 := by
    have h : (2:ℕ)^80 * Q^2 ≤ S*M^2 := by exact_mod_cast hs
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < M^2 by positivity)
  calc
    M * Q * M^2 = M^3 * Q := by ring
    _ ≤ Q * Q := Nat.mul_le_mul_right _ hroom
    _ = Q^2 := (sq _).symm
    _ ≤ S * M^2 := hi

end Bridge.Rates

end

end Part

/- Bridge.Schedule -/
section Part

/-!
# Relating repeat count and address length

One extra repeat suffices to cover the address logarithm. The unary
resets add a constant to the total segment length. The two integer
rate bounds control the minimum number of leaves and ensure that the
number of slots covers even the largest batches.
-/

noncomputable section
namespace Bridge.Rates
open Disclosure Finset Staged
open scoped Classical BigOperators

variable {ds : Schedule} {n S D : ℕ}

def repeats (ds : Schedule) (n : ℕ) := levels n / lengthRate ds + 1
def seq (ds : Schedule) (n : ℕ) := runs ds (repeats ds n)
def slack (ds : Schedule) := lengthRate ds + 64 * ds.length + 1

theorem positive (n : ℕ) : 1 ≤ levels n := Nat.log_pos (by decide) (by omega)

theorem covered (hr : Staged.Rates ds) (n : ℕ) :
    levels n < lengthRate ds * repeats ds n :=
  Nat.lt_mul_div_succ _ hr.pos

theorem span_lower (hr : Staged.Rates ds) (n : ℕ) : levels n < span (seq ds n) := by
  rw [seq, span_runs]
  exact (covered hr n).trans_le (Nat.le_add_right _ _)

theorem span_upper (ds : Schedule) (n : ℕ) :
    span (seq ds n) + 1 ≤ levels n + slack ds := by
  rw [seq, span_runs, repeats, slack, Nat.mul_succ]
  have := Nat.mul_div_le (levels n) (lengthRate ds)
  omega

theorem width_upper (ds : Schedule) (n : ℕ) :
    2 ^ span (seq ds n) ≤ 2 ^ slack ds * (n + 1) := by
  have hn : 2 ^ levels n ≤ n + 2 := Nat.pow_log_le_self _ (by omega)
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
  calc
    _ = 2 ^ (span (seq ds n) + 1) := (pow_succ _ _).symm
    _ ≤ 2 ^ (levels n + slack ds) := Nat.pow_le_pow_right (by decide) (span_upper ds n)
    _ = 2 ^ levels n * 2 ^ slack ds := pow_add _ _ _
    _ ≤ ((n + 1) * 2) * 2 ^ slack ds := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- Exact limiting ratio of the binary logarithm of the number of paths
to the path length. -/
def rate (ds : Schedule) : ℝ :=
  Real.log (growth ds) / (lengthRate ds * Real.log 2)

set_option exponentiation.threshold 1024 in
theorem growth_pos (hr : Staged.Rates ds) : 0 < growth ds := by
  by_contra! h
  have he := hr.gain
  rw [Nat.eq_zero_of_le_zero h,zero_pow (by decide : 1000 ≠ 0)] at he
  omega

theorem rate_lower (hr : Staged.Rates ds) {a b : ℕ} (hb : 0 < b)
    (h : ((2 : ℕ)^lengthRate ds)^a < growth ds ^ b) :
    (a:ℝ) / b < rate ds := by
  have hp := hr.pos
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he := Real.log_lt_log (by positivity : 0 < ((2:ℝ)^lengthRate ds)^a)
    (by exact_mod_cast h : ((2:ℝ)^lengthRate ds)^a < (growth ds:ℝ)^b)
  rw [Real.log_pow,Real.log_pow,Real.log_pow] at he
  rw [rate,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem rate_pos (hr : Staged.Rates ds) : 0 < rate ds :=
  lt_trans (by positivity) (rate_lower hr (by decide) hr.gain)

theorem rate_upper (hr : Staged.Rates ds)
    (h : growth ds ^ 3 < 2 ^ lengthRate ds) : rate ds < 1 / 3 := by
  have hp := hr.pos
  have hG := growth_pos hr
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he := Real.log_lt_log (by positivity : 0 < (growth ds:ℝ)^3)
    (by exact_mod_cast h : (growth ds:ℝ)^3 < 2^lengthRate ds)
  rw [Real.log_pow,Real.log_pow] at he
  rw [rate,div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast at he
  linarith

theorem leaves_power (hr : Staged.Rates ds) (n : ℕ) :
    (n + 1 : ℝ) ^ rate ds ≤ leaves (seq ds n) := by
  have hn : n + 1 ≤ (2 ^ lengthRate ds) ^ repeats ds n := by
    rw [← pow_mul]
    exact (Nat.le_succ _).trans ((Nat.lt_pow_succ_log_self (by decide : 1 < 2)
      (n+2)).le.trans (Nat.pow_le_pow_right (by decide) (covered hr n)))
  have hp := hr.pos
  have hG := growth_pos hr
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he : ((2:ℝ)^lengthRate ds)^rate ds = growth ds := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_rpow (by positivity), Real.log_pow, rate, div_mul_cancel₀ _ (by positivity)]
  rw [seq, leaves_runs, Nat.cast_pow, ← he, ← Real.rpow_mul_natCast (by positivity),
    mul_comm, Real.rpow_natCast_mul (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (rate_pos hr).le

theorem leaves_pos (hr : Staged.Rates ds) (n : ℕ) : 0 < leaves (seq ds n) := by
  rw [seq,leaves_runs]
  exact pow_pos (growth_pos hr) _

theorem leaves_room (hr : Staged.Rates ds) (n : ℕ) :
    leaves (seq ds n)^3 ≤ 2 ^ span (seq ds n) := by
  rw [seq, leaves_runs, span_runs, ← pow_mul, mul_comm (repeats ds n), pow_mul]
  refine (Nat.pow_le_pow_left hr.room _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)

theorem eta_range (hr : Staged.Rates ds) (n : ℕ) :
    eta (seq ds n) ∈ Set.Ioc (0:ℝ) (1/2) := by
  have hm := leaves_pos hr n
  have hh : leaves (seq ds n) ≤ 2 ^ span (seq ds n) := by
    have := (Nat.pow_le_pow_right hm (by decide : 1 ≤ 3)).trans (leaves_room hr n)
    simpa only [pow_one] using this
  have hl : (leaves (seq ds n):ℝ) / 2 ^ span (seq ds n) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hh)
  unfold eta
  exact ⟨by positivity, by linarith⟩

theorem regular (hl : Legal ds) (n : ℕ) : Stages.Regular 64 (seq ds n) := by
  have h := hl.valid (repeats ds n)
  generalize hs : seq ds n = ss
  change Staged.Valid (seq ds n) at h
  rw [hs] at h
  clear hs
  induction ss with
  | nil => simp [Stages.Regular]
  | cons s ss ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨h.head.len_pos,h.head.len_le,h.head.ar_pos,h.head.ar_le.trans (by decide)⟩
    · exact ih h.tail i hi

end Bridge.Rates

end

end Part

/- Bridge.Asymptotic -/
section Part

/-!
# Converting the leaf saving into a power of the input length

The square of the number of leaves pays for the same factor in
slots. The slot exponent is two minus twice the branching rate.
-/

noncomputable section
namespace Bridge.Rates
open Disclosure Finset Staged
open scoped Classical BigOperators

variable {ds : Schedule} {n S D : ℕ}

def allowance (ds : Schedule) (D : ℕ) := D + 2 * (1 + slack ds)

theorem sizes (hr : Staged.Rates ds)
    (hv : leaves (seq ds n) * 2 ^ span (seq ds n) ≤ S)
    (hs : S * leaves (seq ds n)^2 ≤ D * (2 ^ span (seq ds n))^2) :
    Nat.log 2 (n+1) + 3 ≤ span (seq ds n) + 32 + 1 ∧
    span (seq ds n) ≤ allowance ds D * levels n ∧
    levels n ≤ S ∧ S ≤ 2 ^ (allowance ds D * levels n) := by
  have hL := positive n
  have hm := leaves_pos hr n
  have h1 := span_lower hr n
  have h2 := span_upper ds n
  have h3 : slack ds ≤ slack ds * levels n := Nat.le_mul_of_pos_right _ hL
  have h4 : D ≤ D * levels n := Nat.le_mul_of_pos_right _ hL
  have h5 : Nat.log 2 (n+1) ≤ levels n := Nat.log_mono_right (by omega)
  unfold allowance
  rw [add_mul, mul_assoc 2, add_mul, one_mul]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have hh : levels n ≤ 2 ^ span (seq ds n) :=
      h1.le.trans (Nat.lt_pow_self (by decide)).le
    exact (hh.trans (Nat.le_mul_of_pos_left _ hm)).trans hv
  · calc
      _ ≤ S * leaves (seq ds n)^2 := Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ D * (2 ^ span (seq ds n))^2 := hs
      _ ≤ 2^D * (2 ^ span (seq ds n))^2 :=
        Nat.mul_le_mul_right _ (Nat.lt_pow_self (by decide)).le
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)

def slotFactor (ds : Schedule) (D : ℕ) := D * (2 ^ slack ds)^2

theorem slot_bound (hr : Staged.Rates ds)
    (hs : S * leaves (seq ds n)^2 ≤ D * (2 ^ span (seq ds n))^2) :
    (S:ℝ) ≤ slotFactor ds D * (n + 1 : ℝ) ^ (2 - 2 * (rate ds)) := by
  have hn : (0:ℝ) < n + 1 := by positivity
  have hw : S * leaves (seq ds n)^2 ≤ slotFactor ds D * (n+1)^2 := by
    refine hs.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (width_upper ds n) 2)).trans_eq ?_)
    rw [slotFactor, mul_pow, mul_assoc]
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hn (2 * (rate ds)))
  rw [mul_assoc (slotFactor ds D:ℝ), ← Real.rpow_add hn, sub_add_cancel,
    Real.rpow_two, mul_comm 2 (rate ds),
    show (2:ℝ) = (↑(2:ℕ):ℝ) by norm_num, Real.rpow_mul_natCast hn.le]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (leaves_power hr n) 2) (by positivity)) ?_
  exact_mod_cast hw

theorem costs {a b R A k : ℕ} (hr : Staged.Rates ds)
    (hs : S * leaves (seq ds n)^2 ≤ D * (2 ^ span (seq ds n))^2)
    (ha : a ≤ A * S) (ht : a + b + R ≤ A * (n+1) * (levels n)^k * S) :
    CDS.Costs (A * slotFactor ds D) k (3 - 2*(rate ds)) n R a b := by
  have hx := slot_bound hr hs
  have hn : (0:ℝ) < n + 1 := by positivity
  have he : (n+1:ℝ) ^ (3 - 2*(rate ds)) =
      (n+1:ℝ) ^ (2 - 2*(rate ds)) * (n+1) := by
    rw [← Real.rpow_add_one hn.ne']
    congr 1
    ring
  have hh : ((a+b+R:ℕ):ℝ) ≤ (↑(A * slotFactor ds D):ℝ) *
      (n+1:ℝ) ^ (3 - 2*(rate ds)) * (levels n : ℝ)^k := by
    calc
      _ ≤ A * (n+1:ℝ) * (levels n : ℝ)^k * S := by exact_mod_cast ht
      _ ≤ A * (n+1:ℝ) * (levels n : ℝ)^k *
          (slotFactor ds D * (n + 1 : ℝ) ^ (2 - 2 * (rate ds))) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      _ = _ := by rw [he, Nat.cast_mul]; ring
  refine ⟨?_, (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans hh,
    (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans hh⟩
  rw [show (3:ℝ) - 2 * (rate ds) - 1 = 2 - 2 * (rate ds) by ring, Nat.cast_mul,
    mul_assoc]
  exact le_trans (b := (A:ℝ)*S) (by exact_mod_cast ha)
    (mul_le_mul_of_nonneg_left hx (by positivity))

end Bridge.Rates

end

end Part

/- Bridge.FromSchedule -/
section Part

/-!
# The conditional theorem from a schedule

The moment estimates are required uniformly over the repeat count.
The inverse estimate may grow almost linearly in the reciprocal pulse
rate. We enlarge its constant once for the entire protocol family.
-/

noncomputable section
namespace Staged
open Disclosure Finset Bridge.Rates
open scoped Classical BigOperators

private theorem enlarge {J W : Type} [Fintype W] [Fintype J] [DecidableEq J]
    {t : ℕ} {P : Bridge.Model J W t} {C C' η p r : ℝ} {height f : J → ℕ}
    (hc : C ≤ C') (hb : Bridge.Bounds P C η)
    (hv : Bridge.Privacy P C' p r height (fun u => C / (f u : ℝ))) :
    Bridge.Bounds P C' η ∧ Bridge.Privacy P C' p r height (fun u => C' / (f u : ℝ)) := by
  refine ⟨{ hb with one_le := hb.one_le.trans hc, thin := fun z => (hb.thin z).trans hc },
    { hv with nonneg := ?_, step := ?_ }⟩
  · intro j
    exact (hv.nonneg j).trans (div_le_div_of_nonneg_right hc (by positivity))
  · intro E j hj hs
    exact (hv.step E j hj hs).trans (div_le_div_of_nonneg_right hc (by positivity))

theorem fromSchedule (ds : Schedule) (hr : Rates ds) (hl : Legal ds)
    (h : ∃ (t : ℕ) (P : Plan t) (C : ℝ), 1 ≤ C ∧ ∀ m : ℕ,
      let ss := runs ds m
      Bridge.Bounds (model P ss) C (eta ss) ∧
        ∀ (U : ℝ), 1 ≤ U → ∀ r : ℝ, r ∈ Set.Ioc (0:ℝ) (1/2) →
          eta ss ≤ U^128 * r →
          Bridge.Privacy (model P ss) (C * U^127) 2 r depth (fun u => C / (scale u : ℝ))) :
    CDS.StageBridge.AtRate (rate ds) := by
  obtain ⟨t,P,C,hc,est⟩ := h
  obtain ⟨U,A,_,hU,hchoose⟩ := Bridge.Rates.choose C hc
  have hc' : C ≤ C * U^127 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hU)
  let D := A * 2^80
  obtain ⟨T,build⟩ := Bridge.staged 64 (allowance ds D) t (C*U^127) 2 (by decide)
    (by constructor <;> norm_num)
  refine ⟨T * slotFactor ds D, 2*t+5, ?_⟩
  intro n _ X f
  let ss := seq ds n
  obtain ⟨S,r,_,_,hrate,he,ht,hhi,hlo,hup⟩ := hchoose (eta ss) (eta_range hr n)
  obtain ⟨hb,hv⟩ := est (repeats ds n)
  obtain ⟨hb',hv'⟩ := enlarge (f := @scale ss) hc' hb (hv U hU r hrate he)
  have hlo' : 1 ≤ (S:ℝ) * ((leaves ss:ℝ) / ↑((2:ℕ)^span ss) / 2^40)^2 := by
    simpa only [eta, Nat.cast_pow, Nat.cast_ofNat] using hlo
  have hup' : (S:ℝ) * ((leaves ss:ℝ) / ↑((2:ℕ)^span ss) / 2^40)^2 ≤ A := by
    simpa only [eta, Nat.cast_pow, Nat.cast_ofNat] using hup
  obtain ⟨hvol,hS⟩ := slots (leaves_pos hr n) (by positivity) (leaves_room hr n) hlo' hup'
  obtain ⟨h1,h2,h3,h4⟩ := sizes hr hvol hS
  obtain ⟨R,a,b,q,hq,ha,hb⟩ := build n S ss P r (eta ss) (regular hl n)
    h1 h2 hvol h3 h4 hb' hv' ht hhi X f
  exact ⟨R,a,b,q,hq,costs hr hS ha hb⟩

end Staged

end

end Part

/- Staged.Conclusion -/
section Part

/-!
# From the inverse moment certificate to conditional CDS

The U parameter controls how rare the pulse can be relative to a
path hit. A positive inverse exponent of at least 1/128 saves one
power of U. This saving suffices to meet both error constraints.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

variable {ss : Seq} {ds : Schedule} {t : ℕ} {P : Plan t} {ν r U₀ : ℝ}

def loss (ds : Schedule) : ℝ := 2 ^ (64*ds.length + 40)

lemma loss_ge (ds : Schedule) : 1 ≤ loss ds := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

lemma eta_eq (ds : Schedule) (n : ℕ) :
    eta (runs ds n) = ratio ds ^ n / loss ds := by
  rw [eta,leaves_runs,span_runs,loss,ratio,pow_add,pow_add,div_pow,Nat.cast_pow,pow_mul]
  ring

lemma scalar_bound (n : ℕ) (hν : ν ∈ Set.Icc (1/128:ℝ) 1) (hr : 0 < r)
    (hu : 1 ≤ U₀) (h : eta (runs ds n) ≤ U₀^128 * r) :
    r^(ν-1) * (((ratio ds) ^ (1-ν))^n * (64:ℝ)^ν) ≤
      loss ds * U₀^127 * 64 := by
  have hn : 0 ≤ ratio ds := by unfold ratio; positivity
  have hu' : 0 < U₀ := by linarith
  have hl := loss_ge ds
  have h' : ratio ds ^ n / r ≤ loss ds * U₀^128 := by
    rw [eta_eq, div_le_iff₀ (by linarith : 0 < loss ds)] at h
    rw [div_le_iff₀ hr]
    linarith
  have he : 0 ≤ 1 - ν := by linarith [hν.2]
  calc
    _ = (ratio ds ^ n / r) ^ (1-ν) * (64:ℝ)^ν := by
      rw [Real.div_rpow (by positivity) hr.le,← Real.rpow_natCast_mul hn,
        mul_comm (n : ℝ), Real.rpow_mul_natCast hn, show ν-1 = -(1-ν) by ring,
        Real.rpow_neg hr.le]
      ring
    _ ≤ (loss ds * U₀^128) ^ (1-ν) * (64:ℝ) := by
      exact mul_le_mul (Real.rpow_le_rpow (by positivity) h' he)
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 64) hν.2).trans_eq (Real.rpow_one _)) (by positivity)
        (Real.rpow_nonneg (mul_nonneg (by linarith) (by positivity)) _)
    _ ≤ _ := by
      rw [Real.mul_rpow (by linarith : 0 ≤ loss ds) (by positivity),← Real.rpow_natCast_mul hu'.le]
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by linarith))
        (by norm_num)
      · exact (Real.rpow_le_rpow_of_exponent_le hl (by linarith [hν.1] : 1-ν ≤ 1)).trans_eq (Real.rpow_one _)
      · rw [← Real.rpow_natCast U₀ 127]
        exact Real.rpow_le_rpow_of_exponent_le hu (by norm_num; linarith [hν.1])

lemma inverse_suffix (hd : ds ≠ []) (hl : Legal ds) (hc : Certificate ds)
    (n : ℕ) (law : Law P (runs ds n)) (hr : 0 < r) (hu : 1 ≤ U₀)
    (h : eta (runs ds n) ≤ U₀^128 * r) :
    (𝔼 w : Word (runs ds n), (phi P 1 w + r)⁻¹) ≤
      ds.length * (loss ds * U₀^127 * 64) := by
  apply telescope P ds hd
  intro pre d rest he
  obtain ⟨ν,hν,hb⟩ := slice_estimate hl hc n law pre d rest he
  have he' : cutoff pre (d::rest) n ≤ cutoff (pre++[d]) rest n := by
    rw [cutoff_step,cutoff,endBit]
    omega
  exact (truncated_delta (hl.valid n) law he' hr (ν:=ν) ⟨by linarith [hν.1],hν.2⟩).trans
    ((mul_le_mul_of_nonneg_left hb (by positivity)).trans (scalar_bound n hν hr hu h))

lemma leading (v : Valid ss) (law : Law P ss) (hr : 0 < r) :
    (𝔼 w, ((𝔼 D, (model P ss).density 1 D w) + r)⁻¹) ≤
    8 * (𝔼 w : Word ss, (phi P 1 w + r)⁻¹) + 1 := by
  have h0 (w : Word ss) :
      ((𝔼 D, (model P ss).density 1 D (0,w)) + r)⁻¹ ≤ 8 * (phi P 1 w + r)⁻¹ := by
    have e : (𝔼 D, (model P ss).density 1 D (0,w)) = phi P 1 w / 8 := by
      rw [phi, ← Tree.avg_div_const]
      apply Tree.avg_congr
      intro D
      simp only [Bridge.Model.density,model,Y,Tree.stop_zero,mul_zero,zero_add,sub_zero]
      ring
    rw [e, ← div_eq_mul_inv, ← inv_div (phi P 1 w + r) 8, inv_le_inv₀ (by linarith [phi_pos v law w]) (by linarith [phi_pos v law w])]
    linarith
  have h1 (w : Word ss) : ((𝔼 D, (model P ss).density 1 D (1,w)) + r)⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (le_add_of_le_of_nonneg ?_ hr.le)
    rw [← Fintype.expect_const (ι:=Draw ss t) (1 : ℝ)]
    apply Tree.avg_le
    intro D
    simp only [Bridge.Model.density,model,Tree.stop_one,sub_self]
    linarith [weight_le v law D,
      mul_nonneg (weight_nn law D) (suffix_nn P 0 D w)]
  rw [Tree.avg_prod,Tree.avg_bit]
  have h0' := Tree.avg_le h0
  rw [← mul_expect] at h0'
  have h1' := Tree.avg_le h1
  rw [Fintype.expect_const] at h1'
  have hn : 0 ≤ 𝔼 w : Word ss, (phi P 1 w + r)⁻¹ :=
    Tree.avg_nonneg fun w => inv_nonneg.mpr (by linarith [phi_pos v law w])
  linarith

/-- A single law and a common constant work for all repeat counts.
The inverse estimate holds for every positive regularizer. -/
theorem tree_estimates (ds : Schedule) (hr : Rates ds) (hl : Legal ds) (hc : Certificate ds) :
    ∃ (t : ℕ) (P : Plan t) (C : ℝ), 1 ≤ C ∧
      (∀ m : ℕ, Law P (runs ds m)) ∧ ∀ m : ℕ,
      let ss := runs ds m
      Bridge.Bounds (model P ss) C (eta ss) ∧
        (∀ U : ℝ, 1 ≤ U → ∀ r : ℝ, 0 < r → eta ss ≤ U^128 * r →
          (𝔼 w, ((𝔼 D, (model P ss).density 1 D w) + r)⁻¹) ≤ C * U^127) ∧
        (∀ E j, j ∉ E → Early (depth j) E →
          Bridge.influence 2 ((model P ss).density 1) E j ≤ C / (scale j : ℝ)) := by
  obtain ⟨t,P,law⟩ := plan_exists hl
  obtain ⟨B,hB,hinf⟩ := influence_bound t
  have hd : ds ≠ [] := by
    rintro rfl
    have := hr.pos
    simp [lengthRate] at this
  let C := B + 512 * ds.length * loss ds
  have hloss := loss_ge ds
  have hC : B ≤ C := le_add_of_nonneg_right
    (mul_nonneg (by positivity) (by linarith))
  have hC' := hB.trans hC
  refine ⟨t,P,C,hC',law,fun n => ⟨bounds (hl.valid n) (law n) hC',?_,?_⟩⟩
  · intro U₀ hu r hr' h
    have h1 := inverse_suffix hd hl hc n (law n) hr' hu h
    have h2 := leading (hl.valid n) (law n) hr'
    have h3 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hu (n:=127))
    dsimp [C]
    linarith only [h1,h2,h3]
  · intro E j hj he
    exact (hinf (hl.valid n) (law n) E j hj he).trans
      (div_le_div_of_nonneg_right hC (by positivity))

theorem conditional_of_certificate (ds : Schedule) (hr : Rates ds) (hl : Legal ds)
    (hc : Certificate ds) : CDS.StageBridge.AtRate (Bridge.Rates.rate ds) := by
  obtain ⟨t,P,C,hC,_,h⟩ := tree_estimates ds hr hl hc
  refine fromSchedule ds hr hl ⟨t,P,C,hC,fun n => ⟨(h n).1,?_⟩⟩
  intro U₀ hu r hr' he
  exact ⟨by constructor <;> norm_num,hr',(h n).2.1 U₀ hu r hr'.1 he,
    fun _ => div_nonneg (by linarith) (by positivity),(h n).2.2⟩

end Staged

end

end Part

/- Exact.Code -/
section Part

/-!
# Sharing a bit among independent copies

A codeword of length `l` is a function of one secret bit and `k` uniform
bits. Codewords for different secrets differ in at least a tenth of the
positions, so the secret survives errors in fewer than a twentieth of
the positions. Every set of at most a tenth of the positions has the
same law for both secrets. A uniform matrix and a uniform shift give
such a code with positive probability. The proof counts the pairs that
violate one of the two properties.
-/

noncomputable section

namespace CDS.Compiler
open scoped BigOperators Classical
open Finset

/-- A code of length `l` with `k` uniform bits. -/
structure GoodCode (l k : ℕ) where
  enc : Bit → (Fin k → Bit) → (Fin l → Bit)
  far : ∀ u u', l ≤ 10 * hammingDist (enc 0 u) (enc 1 u')
  hidden : ∀ S : Finset (Fin l), 10 * S.card ≤ l →
    ∃ φ : (Fin k → Bit) ≃ (Fin k → Bit), ∀ u, ∀ i ∈ S, enc 1 (φ u) i = enc 0 u i

namespace Code

/-- The words of length `l` with at most `t` ones. -/
def light (l t : ℕ) : Finset (Fin l → Bit) := univ.filter fun c => hammingNorm c ≤ t

theorem zeros_add_norm {l : ℕ} (c : Fin l → Bit) :
    (univ.filter fun i => c i = 0).card + hammingNorm c = l := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin l)))
    (fun i => c i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- The weight of a word is `9` to the number of its zeros. -/
def weight {l : ℕ} (c : Fin l → Bit) : ℕ := ∏ i, if c i = 0 then 9 else 1

theorem sum_weight (l : ℕ) : ∑ c : Fin l → Bit, weight c = 10 ^ l := by
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : Fin l) (b : Bit) => (if b = 0 then 9 else 1 : ℕ))]
  have h2 : ∑ b : Bit, (if b = 0 then 9 else 1 : ℕ) = 10 := by decide
  simp [h2]

theorem weight_eq {l : ℕ} (c : Fin l → Bit) :
    weight c = 9 ^ (univ.filter fun i => c i = 0).card := by
  unfold weight
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- The weights of all words add up to `10 ^ l`, and a word
with at most `t` ones has weight at least `9 ^ (l - t)`. -/
theorem card_light_mul {l t : ℕ} : (light l t).card * 9 ^ (l - t) ≤ 10 ^ l := by
  calc (light l t).card * 9 ^ (l - t) = ∑ _c ∈ light l t, 9 ^ (l - t) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ c ∈ light l t, weight c := by
        apply Finset.sum_le_sum
        intro c hc
        rw [weight_eq]
        apply Nat.pow_le_pow_right (by norm_num)
        have hz := zeros_add_norm c
        have hn : hammingNorm c ≤ t := (Finset.mem_filter.mp hc).2
        omega
    _ ≤ ∑ c : Fin l → Bit, weight c := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 10 ^ l := sum_weight l

private theorem pow_split {x y s : ℕ} (hb : x ≤ y) (h4 : 2 * x ^ 4 ≤ y ^ 4) :
    2 * (x ^ s * x ^ 4) ≤ y ^ s * y ^ 4 := by
  have hs : x ^ s ≤ y ^ s := Nat.pow_le_pow_left hb s
  calc 2 * (x ^ s * x ^ 4) = x ^ s * (2 * x ^ 4) := by ring
    _ ≤ y ^ s * y ^ 4 := Nat.mul_le_mul hs h4

/-- For `t ≥ 4`, twice the number of words of length `10 t` with at most `t`
ones is at most `2 ^ (5 t)`. -/
theorem two_mul_card_light {t : ℕ} (ht : 4 ≤ t) :
    2 * (light (10 * t) t).card ≤ 2 ^ (5 * t) := by
  have h := card_light_mul (l := 10 * t) (t := t)
  have h9 : 10 * t - t = 9 * t := by omega
  rw [h9] at h
  have hnum : 2 * 10 ^ (10 * t) ≤ 2 ^ (5 * t) * 9 ^ (9 * t) := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 4 := ⟨t - 4, by omega⟩
    have e1 : 10 ^ (10 * (s + 4)) = (10 ^ 10) ^ s * (10 ^ 10) ^ 4 := by
      rw [← pow_add, ← pow_mul]
    have e2 : 2 ^ (5 * (s + 4)) * 9 ^ (9 * (s + 4)) =
        (2 ^ 5 * 9 ^ 9) ^ s * (2 ^ 5 * 9 ^ 9) ^ 4 := by
      rw [← pow_add, mul_pow, ← pow_mul, ← pow_mul]
    rw [e1, e2]
    exact pow_split (by norm_num) (by norm_num)
  have hpos : 0 < 9 ^ (9 * t) := by positivity
  have hmul : 2 * (light (10 * t) t).card * 9 ^ (9 * t) ≤ 2 ^ (5 * t) * 9 ^ (9 * t) := by
    calc 2 * (light (10 * t) t).card * 9 ^ (9 * t)
        = 2 * ((light (10 * t) t).card * 9 ^ (9 * t)) := by ring
      _ ≤ 2 * 10 ^ (10 * t) := Nat.mul_le_mul_left 2 h
      _ ≤ _ := hnum
  exact Nat.le_of_mul_le_mul_right hmul hpos

abbrev Mat (l k : ℕ) := Matrix (Fin l) (Fin k) Bit

/-- A nonzero combination of the rows vanishes for one matrix in `2 ^ k`. -/
theorem card_vecMul_zero {l k : ℕ} (a : Fin l → Bit) (ha : a ≠ 0) :
    count (fun G : Mat l k => Matrix.vecMul a G) 0 * 2 ^ k = Nat.card (Mat l k) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  have key : ∀ x : Bit, x ≠ 0 → x = 1 := by decide
  have hi1 : a i₀ = 1 := key _ hi₀
  let E (b : Fin k → Bit) : Mat l k := Matrix.of fun i j => if i = i₀ then b j else 0
  have hE (b : Fin k → Bit) : Matrix.vecMul a (E b) = b := by
    funext j
    change ∑ i, a i * (if i = i₀ then b j else 0) = b j
    rw [Finset.sum_eq_single i₀]
    · simp [hi1]
    · intro i _ hi
      simp [hi]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  have hfib (b : Fin k → Bit) : count (fun G : Mat l k => Matrix.vecMul a G) b =
      count (fun G : Mat l k => Matrix.vecMul a G) 0 := by
    symm
    apply Nat.card_congr
    refine (Equiv.addRight (E b)).subtypeEquiv fun G => ?_
    change Matrix.vecMul a G = 0 ↔ Matrix.vecMul a (G + E b) = b
    rw [Matrix.vecMul_add, hE]
    constructor
    · intro h
      rw [h, zero_add]
    · intro h
      exact add_right_cancel (h.trans (zero_add b).symm)
  have htot := total_count (fun G : Mat l k => Matrix.vecMul a G)
  rw [← htot, Finset.sum_congr rfl (fun b _ => hfib b), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_comm]

/-- The matrix and the shift give a code with the two properties. -/
def Good (t : ℕ) (ω : Mat (10 * t) (5 * t) × (Fin (10 * t) → Bit)) : Prop :=
  (∀ w : Fin (5 * t) → Bit, t < hammingNorm (ω.1.mulVec w + ω.2)) ∧
  (∀ a : Fin (10 * t) → Bit, a ≠ 0 → hammingNorm a ≤ t → Matrix.vecMul a ω.1 ≠ 0)

theorem exists_good {t : ℕ} (ht : 4 ≤ t) : ∃ ω, Good t ω := by
  by_contra hno
  push Not at hno
  obtain ⟨V, hVdef⟩ : ∃ V, V = (light (10 * t) t).card := ⟨_, rfl⟩
  have hV : 2 * V ≤ 2 ^ (5 * t) := hVdef ▸ two_mul_card_light ht
  have hV1 : 1 ≤ V := hVdef ▸ Finset.card_pos.mpr ⟨0, by simp [light]⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = Fintype.card (Mat (10 * t) (5 * t)) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hMdef ▸ Fintype.card_pos
  let bad₁ (w : Fin (5 * t) → Bit) : Finset (Mat (10 * t) (5 * t) × (Fin (10 * t) → Bit)) :=
    univ.filter fun ω => hammingNorm (ω.1.mulVec w + ω.2) ≤ t
  let bad₂ (a : Fin (10 * t) → Bit) : Finset (Mat (10 * t) (5 * t) × (Fin (10 * t) → Bit)) :=
    univ.filter fun ω => Matrix.vecMul a ω.1 = 0
  have hcover : (univ : Finset (Mat (10 * t) (5 * t) × (Fin (10 * t) → Bit))) ⊆
      univ.biUnion bad₁ ∪ ((light (10 * t) t).erase 0).biUnion bad₂ := by
    intro ω _
    have hω := hno ω
    unfold Good at hω
    rw [not_and_or] at hω
    rcases hω with h | h
    · push Not at h
      obtain ⟨w, hw⟩ := h
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨w, mem_univ _, by simp [bad₁, hw]⟩)
    · push Not at h
      obtain ⟨a, ha0, hat, haG⟩ := h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨a, by simp [light, ha0, hat], by simp [bad₂, haG]⟩)
  have h1 : ∀ w, (bad₁ w).card = M * V := by
    intro w
    have hbij : (bad₁ w).card =
        ((univ : Finset (Mat (10 * t) (5 * t))) ×ˢ light (10 * t) t).card := by
      refine Finset.card_bij (fun ω _ => (ω.1, ω.1.mulVec w + ω.2)) ?_ ?_ ?_
      · intro ω hω
        simp only [bad₁, mem_filter, mem_univ, true_and] at hω
        simp [light, hω]
      · rintro ⟨G, v⟩ _ ⟨G', v'⟩ _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, h2⟩ := h
        exact Prod.ext rfl (add_left_cancel h2)
      · rintro ⟨G, c⟩ hc
        simp only [mem_product, mem_univ, true_and, light, mem_filter] at hc
        refine ⟨(G, c - G.mulVec w), ?_, ?_⟩
        · simp [bad₁, hc]
        · simp
    rw [hbij, Finset.card_product, Finset.card_univ, hMdef, hVdef]
  have h2 : ∀ a ∈ (light (10 * t) t).erase 0,
      (bad₂ a).card * 2 ^ (5 * t) = M * 2 ^ (10 * t) := by
    intro a ha
    have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
    have hprod : bad₂ a = (univ.filter fun G : Mat (10 * t) (5 * t) => Matrix.vecMul a G = 0) ×ˢ
        (univ : Finset (Fin (10 * t) → Bit)) := by
      ext ⟨G, v⟩
      simp [bad₂]
    have hz := card_vecMul_zero (k := 5 * t) a ha0
    have hcount : count (fun G : Mat (10 * t) (5 * t) => Matrix.vecMul a G) 0 =
        (univ.filter fun G : Mat (10 * t) (5 * t) => Matrix.vecMul a G = 0).card := by
      simp [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hc : Fintype.card (Fin (10 * t) → Bit) = 2 ^ (10 * t) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [Nat.card_eq_fintype_card, ← hMdef] at hz
    rw [hprod, Finset.card_product, Finset.card_univ, ← hcount, hc, ← hz]
    ring
  have hΩ : Fintype.card (Mat (10 * t) (5 * t) × (Fin (10 * t) → Bit)) = M * 2 ^ (10 * t) := by
    rw [Fintype.card_prod, ← hMdef, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hle := Finset.card_le_card hcover
  rw [Finset.card_univ, hΩ] at hle
  have hle2 := hle.trans (Finset.card_union_le _ _)
  have hs1 : (univ.biUnion bad₁).card ≤ 2 ^ (5 * t) * (M * V) := by
    refine Finset.card_biUnion_le.trans ?_
    rw [Finset.sum_congr rfl (fun w _ => h1 w), Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hs2 : (((light (10 * t) t).erase 0).biUnion bad₂).card * 2 ^ (5 * t) ≤
      (V - 1) * (M * 2 ^ (10 * t)) := by
    refine (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (by simp [light]), hVdef]
  have hPP : 2 ^ (10 * t) = 2 ^ (5 * t) * 2 ^ (5 * t) := by
    rw [← pow_add]
    congr 1
    omega
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (5 * t) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = M * 2 ^ (10 * t) := ⟨_, rfl⟩
  rw [← hP] at hV hs1 hs2 hPP
  rw [← hW] at hle2 hs2
  have hW1 : 1 ≤ W := by
    rw [hW]
    exact Nat.mul_pos hM1 (by positivity)
  have hmain : W * P ≤ W * V + (V - 1) * W := by
    calc W * P ≤ ((univ.biUnion bad₁).card +
          (((light (10 * t) t).erase 0).biUnion bad₂).card) * P := Nat.mul_le_mul_right P hle2
      _ = (univ.biUnion bad₁).card * P + (((light (10 * t) t).erase 0).biUnion bad₂).card * P := by
          ring
      _ ≤ P * (M * V) * P + (V - 1) * W := Nat.add_le_add (Nat.mul_le_mul_right P hs1) hs2
      _ = W * V + (V - 1) * W := by
          rw [hW, hPP]
          ring
  have hx : (V - 1) * W = W * V - W := by
    rw [Nat.sub_mul, one_mul, mul_comm]
  have h2x : W * (2 * V) ≤ W * P := Nat.mul_le_mul_left W hV
  have hxW : W ≤ W * V := Nat.le_mul_of_pos_right W hV1
  have e2 : W * (2 * V) = 2 * (W * V) := by ring
  omega

/-- For `t ≥ 4` there is a code of length `10 t` with `5 t` uniform bits. -/
theorem exists_code {t : ℕ} (ht : 4 ≤ t) : Nonempty (GoodCode (10 * t) (5 * t)) := by
  obtain ⟨⟨G, v⟩, hfar, hdual⟩ := exists_good ht
  refine ⟨{ enc := fun s u i => G.mulVec u i + s * v i, far := ?_, hidden := ?_ }⟩
  · intro u u'
    have h := hfar (u + u')
    have hd : hammingDist (fun i => G.mulVec u i + 0 * v i) (fun i => G.mulVec u' i + 1 * v i) =
        hammingNorm (G.mulVec (u + u') + v) := by
      rw [hammingDist_eq_hammingNorm]
      congr 1
      funext i
      change -(G.mulVec u i + 0 * v i) + (G.mulVec u' i + 1 * v i) = (G.mulVec (u + u') + v) i
      rw [Matrix.mulVec_add, CharTwo.neg_eq]
      simp only [Pi.add_apply]
      ring
    rw [hd]
    change t < hammingNorm (G.mulVec (u + u') + v) at h
    omega
  · intro S hS
    have hSt : S.card ≤ t := by omega
    let A : Matrix S (Fin (5 * t)) Bit := G.submatrix (fun i : S => (i : Fin (10 * t))) id
    have hinj : Function.Injective A.vecMul := by
      intro c c' hcc
      by_contra hne
      have hd0 : c - c' ≠ 0 := fun h => hne (sub_eq_zero.mp h)
      have hcc' : Matrix.vecMul c A = Matrix.vecMul c' A := hcc
      have hdA : Matrix.vecMul (c - c') A = 0 := by
        rw [Matrix.sub_vecMul, hcc', sub_self]
      let a : Fin (10 * t) → Bit := fun i => if h : i ∈ S then (c - c') ⟨i, h⟩ else 0
      have ha0 : a ≠ 0 := by
        intro h
        apply hd0
        funext i
        have := congrFun h i.1
        simpa [a, i.2] using this
      have hnorm : hammingNorm a ≤ t := by
        refine le_trans ?_ hSt
        unfold hammingNorm
        apply Finset.card_le_card
        intro i hi
        by_contra hiS
        simp [a, hiS] at hi
      have haG : Matrix.vecMul a G = 0 := by
        funext j
        have hj : ∑ i : S, (c - c') i * A i j = 0 := congrFun hdA j
        change ∑ i, a i * G i j = 0
        calc ∑ i, a i * G i j = ∑ i ∈ S, a i * G i j :=
              (Finset.sum_subset (Finset.subset_univ S) (f := fun i => a i * G i j)
                (fun i _ hi => by simp [a, hi])).symm
          _ = ∑ i : S, a i * G i j := (Finset.sum_coe_sort S (fun i => a i * G i j)).symm
          _ = ∑ i : S, (c - c') i * A i j := by
              apply Finset.sum_congr rfl
              intro i _
              simp [a, A, i.2]
          _ = 0 := hj
      exact hdual a ha0 hnorm haG
    have hsurj : Function.Surjective A.mulVec := by
      have hrank := (Matrix.vecMul_injective_iff.mp hinj).rank_matrix
      rw [Matrix.rank, ← Module.finrank_pi (ZMod 2)] at hrank
      exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrank)
    obtain ⟨uS, huS⟩ := hsurj (fun i : S => v i)
    refine ⟨Equiv.addRight uS, fun u i hi => ?_⟩
    have hi' : G.mulVec uS i = v i := congrFun huS ⟨i, hi⟩
    change G.mulVec (u + uS) i + 1 * v i = G.mulVec u i + 0 * v i
    rw [Matrix.mulVec_add, Pi.add_apply, hi', one_mul, zero_mul, add_zero, add_assoc,
      CharTwo.add_self_eq_zero, add_zero]

end Code
end CDS.Compiler

end

end Part

/- Exact.Mixture -/
section Part

/-!
# Privacy of coded products

For each coordinate split the two distributions into a common part
and two remainders. Averaging over the code coins cancels all terms
involving remainders in at most one tenth of the coordinates.
-/

noncomputable section

namespace CDS.Compiler
open scoped BigOperators Classical
open Finset

variable {l k : ℕ}

theorem prod_split (S : Finset (Fin l)) (a b : Fin l → ℝ) :
    (∏ i ∈ S, a i) * ∏ i ∈ Sᶜ, b i = ∏ i, if i ∈ S then a i else b i := by
  rw [← Finset.prod_mul_prod_compl S (fun i => if i ∈ S then a i else b i)]
  congr 1
  · exact Finset.prod_congr rfl (fun i hi => by simp [hi])
  · exact Finset.prod_congr rfl (fun i hi => by simp [Finset.mem_compl.mp hi])

/-- At position `i` each of the two laws on `O` consists of a common part
`m i` and an excess `e i b` of total weight at most `1 / 50`. The product
of the laws along a codeword expands over the sets `S` of positions that take
the excess. On a small set the two codeword laws agree, so only large sets
contribute, and their total weight is small. -/
theorem code_mix_core {O : Type} [Fintype O] {q : ℕ} (c : GoodCode l k) (hl : l = 20 * q)
    (m : Fin l → O → ℝ) (e : Fin l → Bit → O → ℝ)
    (hm0 : ∀ i o, 0 ≤ m i o) (he0 : ∀ i b o, 0 ≤ e i b o)
    (hm1 : ∀ i, ∑ o, m i o ≤ 1) (he1 : ∀ i b, ∑ o, e i b o ≤ 1 / 50) :
    ∑ z : Fin l → O, |𝔼 u, ∏ i, (e i (c.enc 0 u i) (z i) + m i (z i)) -
      𝔼 u, ∏ i, (e i (c.enc 1 u i) (z i) + m i (z i))| ≤ 2 / 2 ^ q := by
  have hexp : ∀ (s : Bit) (z : Fin l → O), 𝔼 u, ∏ i, (e i (c.enc s u i) (z i) + m i (z i)) =
      ∑ S : Finset (Fin l), (𝔼 u, ∏ i ∈ S, e i (c.enc s u i) (z i)) * ∏ i ∈ Sᶜ, m i (z i) := by
    intro s z
    calc 𝔼 u, ∏ i, (e i (c.enc s u i) (z i) + m i (z i))
        = 𝔼 u, ∑ S : Finset (Fin l), (∏ i ∈ S, e i (c.enc s u i) (z i)) * ∏ i ∈ Sᶜ, m i (z i) := by
          apply Finset.expect_congr rfl
          intro u _
          exact Fintype.prod_add _ _
      _ = ∑ S : Finset (Fin l), 𝔼 u, (∏ i ∈ S, e i (c.enc s u i) (z i)) * ∏ i ∈ Sᶜ, m i (z i) :=
          Finset.expect_sum_comm _ _ _
      _ = _ := by
          apply Finset.sum_congr rfl
          intro S _
          exact (Finset.expect_mul _ _ _).symm
  have hsmall : ∀ (S : Finset (Fin l)) (z : Fin l → O), 10 * S.card ≤ l →
      𝔼 u, ∏ i ∈ S, e i (c.enc 0 u i) (z i) = 𝔼 u, ∏ i ∈ S, e i (c.enc 1 u i) (z i) := by
    intro S z hS
    obtain ⟨φ, hφ⟩ := c.hidden S hS
    apply Fintype.expect_equiv φ
    intro u
    apply Finset.prod_congr rfl
    intro i hi
    rw [hφ u i hi]
  have hT0 : ∀ (s : Bit) (S : Finset (Fin l)) (z : Fin l → O),
      0 ≤ 𝔼 u, ∏ i ∈ S, e i (c.enc s u i) (z i) := fun s S z =>
    Finset.expect_nonneg fun u _ => Finset.prod_nonneg fun i _ => he0 _ _ _
  have hM0 : ∀ (S : Finset (Fin l)) (z : Fin l → O), 0 ≤ ∏ i ∈ Sᶜ, m i (z i) := fun S z =>
    Finset.prod_nonneg fun i _ => hm0 _ _
  have hS : ∀ (s : Bit) (S : Finset (Fin l)),
      ∑ z : Fin l → O, (𝔼 u, ∏ i ∈ S, e i (c.enc s u i) (z i)) * ∏ i ∈ Sᶜ, m i (z i) ≤
        (1 / 50) ^ S.card := by
    intro s S
    calc ∑ z : Fin l → O, (𝔼 u, ∏ i ∈ S, e i (c.enc s u i) (z i)) * ∏ i ∈ Sᶜ, m i (z i)
        = ∑ z : Fin l → O, 𝔼 u, ∏ i, (if i ∈ S then e i (c.enc s u i) (z i) else m i (z i)) := by
          apply Finset.sum_congr rfl
          intro z _
          rw [Finset.expect_mul]
          apply Finset.expect_congr rfl
          intro u _
          exact prod_split S _ _
      _ = 𝔼 u, ∑ z : Fin l → O, ∏ i, (if i ∈ S then e i (c.enc s u i) (z i) else m i (z i)) :=
          (Finset.expect_sum_comm _ _ _).symm
      _ = 𝔼 u, ∏ i, ∑ o, (if i ∈ S then e i (c.enc s u i) o else m i o) := by
          apply Finset.expect_congr rfl
          intro u _
          exact (Fintype.prod_sum (fun i o => if i ∈ S then e i (c.enc s u i) o else m i o)).symm
      _ ≤ 𝔼 _u : Fin k → Bit, ∏ i : Fin l, (if i ∈ S then (1 / 50 : ℝ) else 1) := by
          apply Finset.expect_le_expect
          intro u _
          apply Finset.prod_le_prod
          · intro i _
            apply Finset.sum_nonneg
            intro o _
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceIte]
              exact he0 _ _ _
            · simp only [hi, ↓reduceIte]
              exact hm0 _ _
          · intro i _
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceIte]
              exact he1 _ _
            · simp only [hi, ↓reduceIte]
              exact hm1 _
      _ = (1 / 50) ^ S.card := by
          rw [Fintype.expect_const, ← prod_split S (fun _ => (1 / 50 : ℝ)) (fun _ => 1),
            Finset.prod_const, Finset.prod_const_one, mul_one]
  calc ∑ z : Fin l → O, |𝔼 u, ∏ i, (e i (c.enc 0 u i) (z i) + m i (z i)) -
        𝔼 u, ∏ i, (e i (c.enc 1 u i) (z i) + m i (z i))|
      ≤ ∑ z : Fin l → O, ∑ S : Finset (Fin l), (if 10 * S.card ≤ l then 0 else
          ((𝔼 u, ∏ i ∈ S, e i (c.enc 0 u i) (z i)) + 𝔼 u, ∏ i ∈ S, e i (c.enc 1 u i) (z i)) *
            ∏ i ∈ Sᶜ, m i (z i)) := by
        apply Finset.sum_le_sum
        intro z _
        rw [hexp 0 z, hexp 1 z, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
        by_cases hS' : 10 * S.card ≤ l
        · simp only [hS', ↓reduceIte]
          rw [hsmall S z hS', sub_self, abs_zero]
        · simp only [hS', ↓reduceIte]
          rw [← sub_mul, abs_mul, abs_of_nonneg (hM0 S z)]
          apply mul_le_mul_of_nonneg_right _ (hM0 S z)
          have h0 := hT0 0 S z
          have h1 := hT0 1 S z
          exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = ∑ S : Finset (Fin l), ∑ z : Fin l → O, (if 10 * S.card ≤ l then 0 else
          ((𝔼 u, ∏ i ∈ S, e i (c.enc 0 u i) (z i)) + 𝔼 u, ∏ i ∈ S, e i (c.enc 1 u i) (z i)) *
            ∏ i ∈ Sᶜ, m i (z i)) := Finset.sum_comm
    _ ≤ ∑ S : Finset (Fin l), (if 10 * S.card ≤ l then 0 else 2 * (1 / 50 : ℝ) ^ S.card) := by
        apply Finset.sum_le_sum
        intro S _
        by_cases hS' : 10 * S.card ≤ l
        · simp [hS']
        · simp only [hS', ↓reduceIte]
          calc ∑ z : Fin l → O, ((𝔼 u, ∏ i ∈ S, e i (c.enc 0 u i) (z i)) +
                𝔼 u, ∏ i ∈ S, e i (c.enc 1 u i) (z i)) * ∏ i ∈ Sᶜ, m i (z i)
              = ∑ z : Fin l → O, (𝔼 u, ∏ i ∈ S, e i (c.enc 0 u i) (z i)) * ∏ i ∈ Sᶜ, m i (z i) +
                ∑ z : Fin l → O, (𝔼 u, ∏ i ∈ S, e i (c.enc 1 u i) (z i)) * ∏ i ∈ Sᶜ, m i (z i) := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro z _
                ring
            _ ≤ (1 / 50) ^ S.card + (1 / 50) ^ S.card := add_le_add (hS 0 S) (hS 1 S)
            _ = 2 * (1 / 50) ^ S.card := by ring
    _ ≤ ∑ S : Finset (Fin l), (1 / 5 : ℝ) ^ S.card * (2 * (1 / 10) ^ (2 * q)) := by
        apply Finset.sum_le_sum
        intro S _
        by_cases hS' : 10 * S.card ≤ l
        · simp only [hS', ↓reduceIte]
          positivity
        · simp only [hS', ↓reduceIte]
          have hlt : 2 * q ≤ S.card := by omega
          have h50 : (1 / 50 : ℝ) ^ S.card = (1 / 5) ^ S.card * (1 / 10) ^ S.card := by
            rw [← mul_pow]
            norm_num
          have h10 : (1 / 10 : ℝ) ^ S.card ≤ (1 / 10) ^ (2 * q) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
          have h5 : (0 : ℝ) ≤ (1 / 5) ^ S.card := by positivity
          rw [h50]
          calc 2 * ((1 / 5 : ℝ) ^ S.card * (1 / 10) ^ S.card)
              = (1 / 5) ^ S.card * (2 * (1 / 10) ^ S.card) := by ring
            _ ≤ (1 / 5) ^ S.card * (2 * (1 / 10) ^ (2 * q)) :=
                mul_le_mul_of_nonneg_left (by linarith) h5
    _ = (6 / 5 : ℝ) ^ l * (2 * (1 / 10) ^ (2 * q)) := by
        rw [← Finset.sum_mul]
        congr 1
        have hbin := Fintype.sum_pow_mul_eq_add_pow (Fin l) (1 / 5 : ℝ) 1
        simp only [one_pow, mul_one, Fintype.card_fin] at hbin
        rw [hbin]
        norm_num
    _ ≤ 2 / 2 ^ q := by
        rw [hl]
        have h1 : (6 / 5 : ℝ) ^ (20 * q) * (2 * (1 / 10) ^ (2 * q)) =
            2 * ((6 / 5) ^ 20 * (1 / 10) ^ 2) ^ q := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
          ring
        rw [h1]
        have h2 : ((6 / 5 : ℝ) ^ 20 * (1 / 10) ^ 2) ≤ 1 / 2 := by norm_num
        have h3 : ((6 / 5 : ℝ) ^ 20 * (1 / 10) ^ 2) ^ q ≤ (1 / 2) ^ q :=
          pow_le_pow_left₀ (by positivity) h2 q
        calc 2 * ((6 / 5 : ℝ) ^ 20 * (1 / 10) ^ 2) ^ q ≤ 2 * (1 / 2) ^ q := by linarith
          _ = 2 / 2 ^ q := by
              rw [one_div, inv_pow]
              ring

/-- If the two laws at each position are within `1 / 100` in total variation
then their coded products, averaged over the code coins, are within
`2 ^ (-q)` in total variation. -/
theorem code_mix_distance {O : Type} [Fintype O] {q : ℕ} (c : GoodCode l k) (hl : l = 20 * q)
    (μ : Fin l → Bit → O → ℝ) (hμ0 : ∀ i b o, 0 ≤ μ i b o)
    (hμ1 : ∀ i b, ∑ o, μ i b o = 1) (hd : ∀ i, ∑ o, |μ i 0 o - μ i 1 o| ≤ 1 / 50) :
    ∑ z : Fin l → O, |𝔼 u, ∏ i, μ i (c.enc 0 u i) (z i) -
      𝔼 u, ∏ i, μ i (c.enc 1 u i) (z i)| ≤ 2 / 2 ^ q := by
  have key := code_mix_core c hl (fun i o => min (μ i 0 o) (μ i 1 o))
    (fun i b o => μ i b o - min (μ i 0 o) (μ i 1 o))
    (fun i o => le_min (hμ0 i 0 o) (hμ0 i 1 o)) ?_ ?_ ?_
  · simp only [sub_add_cancel] at key
    exact key
  · intro i b o
    rcases bit_cases b with rfl | rfl
    · exact sub_nonneg.mpr (min_le_left _ _)
    · exact sub_nonneg.mpr (min_le_right _ _)
  · intro i
    rw [← hμ1 i 0]
    exact Finset.sum_le_sum fun o _ => min_le_left _ _
  · intro i b
    refine le_trans (Finset.sum_le_sum fun o _ => ?_) (hd i)
    rcases bit_cases b with rfl | rfl
    · rcases le_total (μ i 0 o) (μ i 1 o) with h | h
      · rw [min_eq_left h, sub_self]
        exact abs_nonneg _
      · rw [min_eq_right h]
        exact le_abs_self _
    · rcases le_total (μ i 0 o) (μ i 1 o) with h | h
      · rw [min_eq_left h, abs_sub_comm]
        exact le_abs_self _
      · rw [min_eq_right h, sub_self]
        exact abs_nonneg _

end CDS.Compiler

end

end Part

/- Exact.Amplify -/
section Part

/-!
# Amplification on each fiber

The senders run `l` copies, each carrying one coordinate of an encoding of
the secret. Given Bob's vector of messages at address `y`, the tape consists
of uniform code coins and independent tapes on the corresponding fibers.
The correctness proof decodes at any true address `y'`, while the privacy
proof compares the conditional distributions of Alice's vector at `y`.
-/

noncomputable section

namespace CDS.Compiler
open scoped BigOperators Classical
open Finset

variable {X Y R A B : Type} {l k : ℕ}

/-- The amplified protocol. Its tape holds the uniform bits of the code and
one tape of the protocol for each copy. -/
def amplify (p : Protocol X Y R A B) (c : GoodCode l k) :
    Protocol X Y ((Fin k → Bit) × (Fin l → R)) (Fin l → A) (Fin l → B) where
  alice x s t i := p.alice x (c.enc s t.1 i) (t.2 i)
  bob y t i := p.bob y (t.2 i)
  decode x y α β :=
    if ∃ u, 20 * hammingDist (c.enc 0 u) (fun i => p.decode x y (α i) (β i)) < l then 0 else 1

/-- If the referee of the amplified protocol errs, at least a twentieth of
the copies were decoded wrongly. -/
theorem amplify_decode (p : Protocol X Y R A B) (c : GoodCode l k) (x : X) (y : Y)
    (s : Bit) (u : Fin k → Bit) (ρ : Fin l → R)
    (h : (amplify p c).decode x y ((amplify p c).alice x s (u, ρ))
      ((amplify p c).bob y (u, ρ)) ≠ s) :
    l ≤ 20 * hammingDist (fun i => p.decode x y (p.alice x (c.enc s u i) (ρ i)) (p.bob y (ρ i)))
      (c.enc s u) := by
  by_contra hlt
  push Not at hlt
  apply h
  unfold amplify
  dsimp only
  split_ifs with hex
  · rcases bit_cases s with rfl | rfl
    · rfl
    · exfalso
      obtain ⟨u', hu'⟩ := hex
      have hfar := c.far u' u
      have htri := hammingDist_triangle (c.enc 0 u')
        (fun i => p.decode x y (p.alice x (c.enc 1 u i) (ρ i)) (p.bob y (ρ i))) (c.enc 1 u)
      omega
  · rcases bit_cases s with rfl | rfl
    · exfalso
      apply hex
      refine ⟨u, ?_⟩
      rw [hammingDist_comm]
      exact hlt
    · rfl

theorem hammingDist_le_card (d w : Fin l → Bit) (P : Fin l → Prop) {hP : DecidablePred P}
    (h : ∀ i, d i ≠ w i → P i) : hammingDist d w ≤ (univ.filter P).card := by
  unfold hammingDist
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, h i hi.2⟩

abbrev Copies (p : Protocol X Y R A B) (y : Y) (β : Fin l → B) :=
  (i : Fin l) → p.Fiber y (β i)

/-- The fiber of a message vector is a product, including all code coins. -/
def fiberEquiv (p : Protocol X Y R A B) (c : GoodCode l k) (y : Y) (β : Fin l → B) :
    ((Fin k → Bit) × Copies p y β) ≃ (amplify p c).Fiber y β where
  toFun t := ⟨(t.1, fun i => (t.2 i).val), funext (fun i => (t.2 i).property)⟩
  invFun t := (t.val.1, fun i => ⟨t.val.2 i, congrFun t.property i⟩)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Conditional correctness uses only the one-copy bounds for decoding at `y'`. -/
theorem amplify_correct [Fintype R] (p : Protocol X Y R A B) {q : ℕ}
    (c : GoodCode l k) (hl : l = 20 * q) (x : X) (y : Y) (β : Fin l → B)
    (y' : Y) (s : Bit)
    (h : ∀ i b, mass (fun r : p.Fiber y (β i) =>
      decide (p.decode x y' (p.alice x b r.val) (p.bob y' r.val) ≠ b)) true ≤ 1 / 100) :
    mass (fun t : (amplify p c).Fiber y β =>
      decide ((amplify p c).decode x y' ((amplify p c).alice x s t.val)
        ((amplify p c).bob y' t.val) ≠ s)) true ≤ 1 / 2 ^ q := by
  rw [← mass_reindex (fiberEquiv p c y β)]
  rcases isEmpty_or_nonempty (Copies p y β) with hρ | hρ
  · simp [mass]
  have : ∀ i, Nonempty (p.Fiber y (β i)) := fun i => ⟨Classical.choice hρ i⟩
  let E (u : Fin k → Bit) (i : Fin l) (r : p.Fiber y (β i)) :=
    p.decode x y' (p.alice x (c.enc s u i) r.val) (p.bob y' r.val) ≠ c.enc s u i
  have key := mass_prod_le (U := Fin k → Bit) (T := Copies p y β)
    (fun u ρ => q ≤ (univ.filter fun i => E u i (ρ i)).card) _
    (fun u => tail_bound (E u) (1 / 100) 5 (by norm_num) q (fun i => h i (c.enc s u i)))
  refine le_trans (le_trans (mass_mono ?_) key) ?_
  · rintro ⟨u, ρ⟩ herr
    have hdec := amplify_decode p c x y' s u (fun i => (ρ i).val) herr
    dsimp only
    refine le_trans ?_ (hammingDist_le_card
      (fun i => p.decode x y' (p.alice x (c.enc s u i) (ρ i).val) (p.bob y' (ρ i).val))
      (c.enc s u) _ (fun i hi => hi))
    omega
  · rw [Fintype.card_fin, hl]
    have h1 : ((1 : ℝ) + (5 - 1) * (1 / 100)) ^ (20 * q) / 5 ^ q =
        ((1 + (5 - 1) * (1 / 100)) ^ 20 / 5) ^ q := by
      rw [div_pow, ← pow_mul]
    rw [h1]
    have h2 : ((1 : ℝ) + (5 - 1) * (1 / 100)) ^ 20 / 5 ≤ 1 / 2 := by norm_num
    exact (pow_le_pow_left₀ (by norm_num) h2 q).trans (le_of_eq (one_div_pow 2 q))

/-- The two one-copy laws may differ across the coordinates of the vector. -/
theorem amplify_private [Fintype R] [Fintype A] (p : Protocol X Y R A B) {q : ℕ}
    (c : GoodCode l k) (hl : l = 20 * q) (x : X) (y : Y) (β : Fin l → B)
    (h : ∀ i, distance (fun r : p.Fiber y (β i) => p.alice x 0 r.val)
      (fun r : p.Fiber y (β i) => p.alice x 1 r.val) ≤ 1 / 100) :
    distance (fun t : (amplify p c).Fiber y β => (amplify p c).alice x 0 t.val)
      (fun t : (amplify p c).Fiber y β => (amplify p c).alice x 1 t.val) ≤ 1 / 2 ^ q := by
  rw [← distance_reindex (fiberEquiv p c y β)]
  rcases isEmpty_or_nonempty (Copies p y β) with hρ | hρ
  · simp [distance, mass]
  have : ∀ i, Nonempty (p.Fiber y (β i)) := fun i => ⟨Classical.choice hρ i⟩
  let μ (i : Fin l) (s : Bit) := mass (fun r : p.Fiber y (β i) => p.alice x s r.val)
  have hmass (s : Bit) (z : Fin l → A) :
      mass (fun t => (amplify p c).alice x s ((fiberEquiv p c y β) t).val) z =
        𝔼 u, ∏ i, μ i (c.enc s u i) (z i) := by
    refine (mass_fst (fun (u : Fin k → Bit) (ρ : Copies p y β) =>
      fun i => p.alice x (c.enc s u i) (ρ i).val) z).trans ?_
    apply Finset.expect_congr rfl
    intro u _
    exact mass_pi (K := fun i => p.Fiber y (β i)) (fun i r => p.alice x (c.enc s u i) r.val) z
  have hd : ∀ i, ∑ o, |μ i 0 o - μ i 1 o| ≤ 1 / 50 := by
    intro i
    have hi := h i
    change (∑ o, |μ i 0 o - μ i 1 o|) / 2 ≤ 1 / 100 at hi
    linarith
  have hmix := code_mix_distance c hl μ (fun _ _ _ => mass_nonneg _ _)
    (fun _ _ => sum_mass _) hd
  unfold distance
  simp only [hmass]
  refine (div_le_div_of_nonneg_right hmix (by norm_num)).trans (le_of_eq ?_)
  ring

theorem amplify_errors [Fintype R] [Fintype A] (p : Protocol X Y R A B) {q : ℕ}
    (c : GoodCode l k) (hl : l = 20 * q) (f : X → Y → Bool)
    (h : p.ConditionalErrors f (1 / 100)) :
    (amplify p c).ConditionalErrors f (1 / 2 ^ q) := by
  constructor
  · intro x y β y' hxy s
    exact amplify_correct p c hl x y β y' s (fun i => h.1 x y (β i) y' hxy)
  · intro x y β hxy
    exact amplify_private p c hl x y β (fun i => h.2 x y (β i) hxy)

end CDS.Compiler

end

end Part

/- Exact.Selection -/
section Part

/-!
# Hidden selection with a public message

Alice masks two candidates and swaps them with probability one half.
Bob publishes his message and reveals the position and the key of the
selected candidate. For each tape giving the selected value and the
publication of a specified transcript, a unique swap and pair of pads
complete that transcript.
-/

noncomputable section

namespace CDS.Compiler
open scoped BigOperators Classical
open Finset

/-- Scale both discrepancies by the number of wrong guesses and complete
the two histograms with the same filler. The resulting histograms can be
sampled on the original finite tape. -/
theorem correction {R X : Type} [Fintype R] [Fintype X] [Nonempty X]
    (f : Bit → R → X) (J : ℕ) (h : J * excess (f 1) (f 0) ≤ Nat.card R) :
    ∃ g : Bit → R → X, ∀ v, J * count (f 0) v + count (g 0) v =
                              J * count (f 1) v + count (g 1) v := by
  let v₀ : X := Classical.choice inferInstance
  let fill := Nat.card R - J * excess (f 1) (f 0)
  let w (a b : Bit) (v : X) :=
    J * (count (f a) v - count (f b) v) + (if v = v₀ then fill else 0)
  have total (a b : Bit) : ∑ v, w a b v = J * excess (f a) (f b) + fill := by
    simp [w, sum_add_distrib, mul_sum, excess]
  have size : J * excess (f 1) (f 0) + fill = Nat.card R := by dsimp [fill]; omega
  obtain ⟨g₀,h₀⟩ := sample_counts (R := R) (w 1 0) ((total 1 0).trans size)
  obtain ⟨g₁,h₁⟩ := sample_counts (R := R) (w 0 1) (by rw [total, excess_symm, size])
  refine ⟨fun s => if s = 0 then g₀ else g₁, fun v => ?_⟩
  simp only [eq_self, ↓reduceIte, one_ne_zero, h₀, h₁, w]
  have eq : count (f 0) v + (count (f 1) v - count (f 0) v) =
            count (f 1) v + (count (f 0) v - count (f 1) v) := by omega
  simpa only [mul_add, add_assoc] using congrArg (fun z => J * z + (if v = v₀ then fill else 0)) eq

/-- A right guess has one chance in the number of inputs of Bob. -/
theorem guessed_count {Y R O : Type} [Fintype Y] [Fintype R] (y : Y) (f g : R → O) (v : O) :
    count (fun t : Y × R => if t.1 = y then g t.2 else f t.2) v =
      (Fintype.card Y - 1) * count f v + count g v := by
  simp only [count_sum, Fintype.sum_prod_type]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ y)]
  simp only [ite_true, eq_self]
  congr 1
  calc
    _ = ∑ _ ∈ Finset.univ.erase y, ∑ r : R, if f r = v then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [Finset.ne_of_mem_erase hj]
    _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]

namespace Selection
variable {G : Type} [AddCommGroup G]

abbrev Noise (G : Type) := Bool × G × G
abbrev View (G : Type) := (G × G) × Bool × G

def alice (a₀ a₁ : G) (t : Noise G) : G × G :=
  ((if t.1 then a₁ else a₀) + t.2.1, (if t.1 then a₀ else a₁) + t.2.2)

def bob (choice : Bool) (t : Noise G) : Bool × G :=
  let pos := t.1 ^^ choice
  (pos, if pos then t.2.2 else t.2.1)

def recover (v : View G) : G := (if v.2.1 then v.1.2 else v.1.1) - v.2.2

theorem recover_pair (a₀ a₁ : G) (choice : Bool) (t : Noise G) :
    recover (alice a₀ a₁ t, bob choice t) = (if choice then a₁ else a₀) := by
  rcases t with ⟨π,k,l⟩
  cases π <;> cases choice <;> simp [recover, alice, bob]

def pads (a₀ a₁ : G) (choice : Bool) (v : View G) : Noise G :=
  let π := v.2.1 ^^ choice
  (π, v.1.1 - (if π then a₁ else a₀), v.1.2 - (if π then a₀ else a₁))

theorem pads_pair (a₀ a₁ : G) (choice : Bool) (t : Noise G) :
    pads a₀ a₁ choice (alice a₀ a₁ t, bob choice t) = t := by
  rcases t with ⟨π,k,l⟩
  cases π <;> cases choice <;> simp [pads, alice, bob]

theorem pair_pads (a₀ a₁ : G) (choice : Bool) (v : View G)
    (h : (if choice then a₁ else a₀) = recover v) :
    (alice a₀ a₁ (pads a₀ a₁ choice v), bob choice (pads a₀ a₁ choice v)) = v := by
  rcases v with ⟨⟨c,d⟩,pos,key⟩
  cases choice <;> cases pos <;> simp [pads, alice, bob, recover] at h ⊢ <;> simp [h]

theorem fiber {T B : Type} (a₀ a₁ : T → G) (choice : T → Bool) (pub : T → B)
    (v : View G) (b : B) :
    count (fun t : T × Noise G =>
      (alice (a₀ t.1) (a₁ t.1) t.2, pub t.1, bob (choice t.1) t.2)) (v.1, b, v.2) =
    count (fun t => ((if choice t then a₁ t else a₀ t), pub t)) (recover v, b) := by
  apply Nat.card_congr
  have split (t : T) (z : Noise G)
      (h : (alice (a₀ t) (a₁ t) z, pub t, bob (choice t) z) = (v.1, b, v.2)) :
      (alice (a₀ t) (a₁ t) z, bob (choice t) z) = v :=
    Prod.ext (congrArg (fun q : (G × G) × B × Bool × G => q.1) h) (congrArg (fun q => q.2.2) h)
  exact {
    toFun := fun ⟨⟨t,z⟩,ht⟩ =>
      ⟨t, Prod.ext ((recover_pair _ _ _ z).symm.trans (congrArg recover (split t z ht)))
        (congrArg (fun q => q.2.1) ht)⟩
    invFun := fun ⟨t,ht⟩ =>
      let hv := pair_pads (a₀ t) (a₁ t) (choice t) v (congrArg Prod.fst ht)
      ⟨(t,pads (a₀ t) (a₁ t) (choice t) v), Prod.ext (congrArg (fun q : View G => q.1) hv)
        (Prod.ext (congrArg Prod.snd ht) (congrArg (fun q : View G => q.2) hv))⟩
    left_inv := by
      rintro ⟨⟨t,z⟩,ht⟩
      apply Subtype.ext
      change (t,pads (a₀ t) (a₁ t) (choice t) v) = (t,z)
      rw [← split t z ht]
      exact congrArg (Prod.mk t) (pads_pair _ _ _ _)
    right_inv := fun _ => rfl }

end Selection
end CDS.Compiler

end

end Part

/- Exact.Masked -/
section Part

/-!
# Correcting only Alice's message

The tape includes a uniform guess of Bob's input. Alice computes a candidate
for that guess on the fiber of the hypothetical publication. When the guess
is correct Bob releases this candidate. Otherwise he releases Alice's ordinary
message. The count identity for hidden selection includes Bob's publication
in the clear.
-/

noncomputable section

namespace CDS.Compiler
open scoped Classical

variable {X Y R A B G : Type}

abbrev Target (X Y R G : Type) := X → Y → Bit → R → G

variable [AddCommGroup G]

def masked (p : Protocol X Y R G B) (target : Target X Y R G) :
    Protocol X Y ((Y × R) × Selection.Noise G) (G × G) (B × Bool × G) where
  alice x s := fun ⟨⟨j,r⟩,z⟩ => Selection.alice (p.alice x s r) (target x j s r) z
  bob y := fun ⟨⟨j,r⟩,z⟩ => (p.bob y r, Selection.bob (decide (j = y)) z)
  decode x y a b := p.decode x y (Selection.recover (a,b.2)) b.1

theorem masked_count [Fintype Y] [Fintype R] (p : Protocol X Y R G B)
    (target : Target X Y R G) (x : X) (y : Y) (s : Bit) (a : G × G) (b : B) (u : Bool × G) :
    count ((masked p target).view x y s) (a,b,u) =
      (Fintype.card Y - 1) * count (p.view x y s) (Selection.recover (a,u), b) +
        count (fun r => (target x y s r, p.bob y r)) (Selection.recover (a,u), b) := by
  have heq : (fun t : Y × R =>
      ((if decide (t.1 = y) then target x t.1 s t.2 else p.alice x s t.2), p.bob y t.2)) =
      fun t => if t.1 = y then (target x y s t.2, p.bob y t.2) else p.view x y s t.2 := by
    funext t
    rcases t with ⟨j,r⟩
    by_cases hj : j = y <;> simp [hj, Protocol.view]
  unfold Protocol.view masked
  rw [Selection.fiber (fun t : Y × R => p.alice x s t.2) (fun t => target x t.1 s t.2)
    (fun t => decide (t.1 = y)) (fun t => p.bob y t.2) (a,u) b]
  rw [heq]
  exact guessed_count y (p.view x y s) (fun r => (target x y s r, p.bob y r))
    (Selection.recover (a,u), b)

/-- On every fiber the excess to cancel fits on the available tapes. -/
theorem excess_bound [Fintype R] [Fintype A] (u v : R → A) (J : ℕ) {δ : ℝ}
    (hd : distance u v ≤ δ) (hδ : (J : ℝ) * δ ≤ 1) :
    J * excess u v ≤ Nat.card R := by
  rcases isEmpty_or_nonempty R with hR | hR
  · simp [excess, count_sum]
  rw [distance_eq_excess] at hd
  have hpos : (0 : ℝ) < Nat.card R := by exact_mod_cast (Nat.card_pos (α := R))
  have h := (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg J)).trans hδ
  rw [← mul_div_assoc, div_le_one hpos] at h
  exact_mod_cast h

/-- Construct the target on each fiber. Reassembling these functions uses
only the tape and the guessed address. -/
theorem targets [Fintype R] [Fintype G] (p : Protocol X Y R G B) (f : X → Y → Bool)
    (J : ℕ) {δ : ℝ}
    (hp : ∀ x y b, f x y = false → distance (fun r : p.Fiber y b => p.alice x 1 r.val)
      (fun r : p.Fiber y b => p.alice x 0 r.val) ≤ δ) (hδ : (J : ℝ) * δ ≤ 1) :
    ∃ target : Target X Y R G,
      (∀ x y, f x y = true → ∀ s r, target x y s r = p.alice x s r) ∧
      (∀ x y, f x y = false → ∀ v : G × B,
        J * count (p.view x y 0) v + count (fun r => (target x y 0 r, p.bob y r)) v =
        J * count (p.view x y 1) v + count (fun r => (target x y 1 r, p.bob y r)) v) := by
  let base (x : X) (y : Y) (b : B) (s : Bit) (r : p.Fiber y b) := p.alice x s r.val
  have hex (x : X) (y : Y) (b : B) (hxy : f x y = false) :=
    correction (base x y b) J (excess_bound _ _ J (hp x y b hxy) hδ)
  let g (x : X) (y : Y) (b : B) : Bit → p.Fiber y b → G :=
    if hxy : f x y = false then (hex x y b hxy).choose else base x y b
  let target (x : X) (y : Y) (s : Bit) (r : R) := g x y (p.bob y r) s ⟨r,rfl⟩
  have hfib (x : X) (y : Y) (b : B) (s : Bit) :
      (fun r : p.Fiber y b => target x y s r.val) = g x y b s := by
    funext r
    rcases r with ⟨r,rfl⟩
    rfl
  refine ⟨target, ?_, ?_⟩
  · intro x y hxy s r
    simp [target, g, hxy, base]
  · rintro x y hxy ⟨a,b⟩
    unfold Protocol.view
    rw [count_pair, count_pair, count_pair, count_pair, hfib, hfib]
    simpa only [g, dif_pos hxy, base] using (hex x y b hxy).choose_spec a

theorem masked_perfect [Fintype Y] [Fintype R] [Fintype G] (p : Protocol X Y R G B)
    (f : X → Y → Bool) {δ : ℝ}
    (hc : ∀ x y, f x y = true → ∀ s r, p.decode x y (p.alice x s r) (p.bob y r) = s)
    (hp : ∀ x y b, f x y = false → distance (fun r : p.Fiber y b => p.alice x 1 r.val)
      (fun r : p.Fiber y b => p.alice x 0 r.val) ≤ δ)
    (hδ : ((Fintype.card Y - 1 : ℕ) : ℝ) * δ ≤ 1) :
    ∃ target, (masked p target).Perfect f := by
  obtain ⟨target, htrue, hfalse⟩ := targets p f (Fintype.card Y - 1) hp hδ
  refine ⟨target, ?_, ?_⟩
  · rintro x y hxy s ⟨⟨j,r⟩,z⟩
    change p.decode x y (Selection.recover (Selection.alice _ _ z, Selection.bob _ z))
      (p.bob y r) = s
    rw [Selection.recover_pair]
    by_cases hj : j = y
    · subst j
      simp [htrue x y hxy, hc x y hxy]
    · simp [hj, hc x y hxy]
  · rintro x y hxy ⟨a,b,u⟩
    exact (masked_count p target x y 0 a b u).trans
      ((hfalse x y hxy (Selection.recover (a,u),b)).trans (masked_count p target x y 1 a b u).symm)

/-- Embed only Alice's message in the group. -/
def embed (p : Protocol X Y R A B) (e : A ↪ G) : Protocol X Y R G B where
  alice x s r := e (p.alice x s r)
  bob := p.bob
  decode x y a b := Function.extend e (fun v => p.decode x y v b) (fun _ => 0) a

theorem perfect [Fintype Y] [Fintype R] [Fintype A] [Fintype G]
    (p : Protocol X Y R A B) (e : A ↪ G) (f : X → Y → Bool) {δ : ℝ}
    (hc : ∀ x y, f x y = true → ∀ s r, p.decode x y (p.alice x s r) (p.bob y r) = s)
    (hp : ∀ x y b, f x y = false → distance (fun r : p.Fiber y b => p.alice x 1 r.val)
      (fun r : p.Fiber y b => p.alice x 0 r.val) ≤ δ)
    (hδ : ((Fintype.card Y - 1 : ℕ) : ℝ) * δ ≤ 1) :
    ∃ target, (masked (embed p e) target).Perfect f := by
  refine masked_perfect (embed p e) f ?_ ?_ hδ
  · intro x y hxy s r
    change Function.extend e (fun v => p.decode x y v (p.bob y r)) (fun _ => 0)
      (e (p.alice x s r)) = s
    rw [e.injective.extend_apply]
    exact hc x y hxy s r
  · intro x y b hxy
    exact (distance_map e (fun r : p.Fiber y b => p.alice x 1 r.val)
      (fun r => p.alice x 0 r.val)).trans (hp x y b hxy)

end CDS.Compiler

end

end Part

/- Exact.Repair -/
section Part

/-!
# Repair for a fixed input of Alice

Alice can test whether any true address would decode incorrectly. A flag
lets her send the secret in that case. The union bound runs over the
addresses of Bob and works on every fiber of his original message.
-/

noncomputable section

namespace CDS.Compiler
open scoped BigOperators Classical

variable {X Y R A B : Type}

/-- Alice knows `x`, `s` and the tape. She can check all true addresses for
decoding errors. -/
def flag [Fintype Y] (p : Protocol X Y R A B) (f : X → Y → Bool) (x : X) (s : Bit) (r : R) :
    Bool :=
  decide (∃ y, f x y = true ∧ p.decode x y (p.alice x s r) (p.bob y r) ≠ s)

/-- Alice appends her flag and, if the flag is raised, the secret.
The referee uses the appended bit when the flag is raised and decodes
as before otherwise. -/
def repair [Fintype Y] (p : Protocol X Y R A B) (f : X → Y → Bool) :
    Protocol X Y R (A × Bool × Bit) B where
  alice x s r := (p.alice x s r, flag p f x s r, if flag p f x s r then s else 0)
  bob := p.bob
  decode x y a b := if a.2.1 then a.2.2 else p.decode x y a.1 b

/-- The repaired protocol never errs when `f x y` is true. -/
theorem repair_correct [Fintype Y] (p : Protocol X Y R A B) (f : X → Y → Bool) (x : X) (y : Y)
    (hxy : f x y = true) (s : Bit) (r : R) :
    (repair p f).decode x y ((repair p f).alice x s r) ((repair p f).bob y r) = s := by
  by_cases hfl : flag p f x s r = true
  · simp [repair, hfl]
  · have hd : p.decode x y (p.alice x s r) (p.bob y r) = s := by
      by_contra hne
      exact hfl (decide_eq_true ⟨y, hxy, hne⟩)
    simp [repair, hfl, hd]

theorem mass_flag [Fintype Y] [Fintype R] [Fintype A]
    (p : Protocol X Y R A B) (f : X → Y → Bool) {η : ℝ} (hη : 0 ≤ η)
    (h : p.ConditionalErrors f η) (x : X) (s : Bit) (y : Y) (b : B) :
    mass (fun r : p.Fiber y b => decide (flag p f x s r.val = true)) true ≤
      Fintype.card Y * η := by
  let E (y' : Y) (r : p.Fiber y b) := f x y' = true ∧
    p.decode x y' (p.alice x s r.val) (p.bob y' r.val) ≠ s
  calc mass (fun r : p.Fiber y b => decide (flag p f x s r.val = true)) true
      ≤ mass (fun r => decide (∃ y', E y' r)) true :=
        mass_mono fun r hr => by simpa [flag, E] using hr
    _ ≤ ∑ y', mass (fun r => decide (E y' r)) true := mass_exists_le E
    _ ≤ ∑ _y : Y, η := by
        apply Finset.sum_le_sum
        intro y' _
        by_cases hxy : f x y' = true
        · exact (mass_mono fun r hr => hr.2).trans (h.1 x y b y' hxy s)
        · refine le_trans (le_of_eq ?_) hη
          rw [mass_eq_avg]
          simp [E, hxy]
    _ = Fintype.card Y * η := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- On each false cell Alice's repaired message is within `η + 2 |Y| η`
in total variation, conditional on Bob's publication. -/
theorem repair_private [Fintype Y] [Fintype R] [Fintype A]
    (p : Protocol X Y R A B) (f : X → Y → Bool) {η : ℝ} (hη : 0 ≤ η)
    (h : p.ConditionalErrors f η) (x : X) (y : Y) (b : B) (hxy : f x y = false) :
    distance (fun r : (repair p f).Fiber y b => (repair p f).alice x 1 r.val)
      (fun r : (repair p f).Fiber y b => (repair p f).alice x 0 r.val) ≤
      η + 2 * (Fintype.card Y * η) := by
  let pad (a : A) : A × Bool × Bit := (a, false, 0)
  let raw (s : Bit) (r : p.Fiber y b) := pad (p.alice x s r.val)
  let fixed (s : Bit) (r : p.Fiber y b) := (repair p f).alice x s r.val
  have hclose (s : Bit) : distance (fixed s) (raw s) ≤ Fintype.card Y * η := by
    refine (distance_le_mass (fixed s) (raw s)
      (fun r : p.Fiber y b => flag p f x s r.val = true) ?_).trans
      (mass_flag p f hη h x s y b)
    intro r hr
    by_contra hfl
    have hfl' : flag p f x s r.val = false := by simpa using hfl
    apply hr
    simp [raw, fixed, repair, pad, hfl']
  have hpad : distance (raw 1) (raw 0) ≤ η := by
    refine (distance_map pad (fun r : p.Fiber y b => p.alice x 1 r.val)
      (fun r => p.alice x 0 r.val)).trans ?_
    rw [distance_comm]
    exact h.2 x y b hxy
  have h0 := hclose 0
  rw [distance_comm] at h0
  calc distance (fixed 1) (fixed 0)
      ≤ distance (fixed 1) (raw 1) + distance (raw 1) (fixed 0) := distance_triangle _ _ _
    _ ≤ distance (fixed 1) (raw 1) + (distance (raw 1) (raw 0) + distance (raw 0) (fixed 0)) :=
        add_le_add_right (distance_triangle _ _ _) _
    _ ≤ Fintype.card Y * η + (η + Fintype.card Y * η) :=
        add_le_add (hclose 1) (add_le_add hpad h0)
    _ = η + 2 * (Fintype.card Y * η) := by ring

/-- After amplification to errors `2 ^ (-(2 w + 2))` and the repair, the
privacy error is below the threshold of the hidden guess for `2 ^ w` inputs
of Bob. -/
theorem numbers (w : ℕ) :
    ((2 : ℝ) ^ w - 1) * (1 / 2 ^ (2 * (w + 1)) + 2 * (2 ^ w * (1 / 2 ^ (2 * (w + 1))))) ≤ 1 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 ^ w := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hM ▸ one_le_pow₀ (by norm_num)
  have hpow : (2 : ℝ) ^ (2 * (w + 1)) = 4 * M ^ 2 := by
    rw [hM]
    ring
  rw [← hM, hpow]
  have hpos : (0 : ℝ) < 4 * M ^ 2 := by positivity
  have hform : (M - 1) * (1 / (4 * M ^ 2) + 2 * (M * (1 / (4 * M ^ 2)))) =
      (M - 1) * (1 + 2 * M) / (4 * M ^ 2) := by
    field_simp
  rw [hform, div_le_one hpos]
  nlinarith

end CDS.Compiler

end

end Part

/- Exact.Compiler -/
section Part

/-!
# Conditional errors to perfect disclosure

We use 40(n+1) copies and repair Alice's message with two additional bits.
The hidden guess uses a swap bit and two independent pads, each as long as
the repaired message. Bob sends his original vector of messages in the clear.
-/

namespace CDS
open Compiler

private theorem compiler_code (n : ℕ) :
    Nonempty (GoodCode (40 * (n + 1)) (20 * (n + 1))) := by
  rw [show 40 * (n + 1) = 10 * (4 * (n + 1)) by ring,
    show 20 * (n + 1) = 5 * (4 * (n + 1)) by ring]
  exact Code.exists_code (by omega)

private theorem compiler_word {A : Type} [Fintype A] {a : ℕ}
    (h : Nat.card A ≤ 2 ^ a) (l : ℕ) :
    Nonempty (((Fin l → A) × Bool × Bit) ↪ Word (l * a + 2)) := by
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ZMod.card]
  rw [Nat.card_eq_fintype_card] at h
  calc Fintype.card A ^ l * (2 * 2)
      ≤ (2 ^ a) ^ l * (2 * 2) := by gcongr
    _ = 2 ^ (l * a + 2) := by ring

/-- A protocol with both conditional errors at most `1 / 100` gives a
perfect protocol. The new Alice width depends only on her initial width
and the address length. The tape length counts the code coins, all copies,
the guessed address, the swap bit and both pads. -/
theorem conditionalCompiler {n r a b : ℕ} {X R A B : Type} [Fintype A]
    (f : X → Input n → Bool) (p : Protocol X (Input n) R A B)
    (he : p.ConditionalErrors f (1 / 100)) (hc : p.Bits r a b) :
    ∃ (R' A' B' : Type) (q : Protocol X (Input n) R' A' B'), q.Perfect f ∧
      q.Bits (40 * (n + 1) * r + 20 * (n + 1) + n + 1 + 2 * (40 * (n + 1) * a + 2))
        (2 * (40 * (n + 1) * a + 2)) (40 * (n + 1) * b + 40 * (n + 1) * a + 3) := by
  obtain ⟨hRfin, -, hBfin, hR, hA, hB⟩ := hc
  have : Fintype R := Fintype.ofFinite R
  have : Fintype B := Fintype.ofFinite B
  obtain ⟨c⟩ := compiler_code n
  obtain ⟨e⟩ := compiler_word hA (40 * (n + 1))
  have hl : 40 * (n + 1) = 20 * (2 * (n + 1)) := by ring
  have hamp := amplify_errors p c hl f he
  have hY : (Fintype.card (Input n) : ℝ) = 2 ^ n := by
    simp
  have hY1 : 1 ≤ Fintype.card (Input n) := Fintype.card_pos
  obtain ⟨target, hperf⟩ := perfect (repair (amplify p c) f) e f
    (repair_correct (amplify p c) f)
    (repair_private (amplify p c) f (by positivity) hamp)
    (by rw [Nat.cast_sub hY1, Nat.cast_one, hY]; exact numbers n)
  rw [Nat.card_eq_fintype_card] at hR hB
  refine ⟨_, _, _, _, hperf, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      ZMod.card, hR]
    ring
  · rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    refine le_of_eq ?_
    ring
  · rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ZMod.card]
    calc Fintype.card B ^ (40 * (n + 1)) * (2 * 2 ^ (40 * (n + 1) * a + 2))
        ≤ (2 ^ b) ^ (40 * (n + 1)) * (2 * 2 ^ (40 * (n + 1) * a + 2)) := by gcongr
      _ = 2 ^ (40 * (n + 1) * b + 40 * (n + 1) * a + 3) := by ring

end CDS

end Part

/- Staged.Conversion -/
section Part

/-!
# From conditional disclosure to the two target exponents

The conditional estimate has a strict saving in the power of the
address length. We use that saving to absorb the logarithmic overhead.
The compiler then gives perfect disclosure, charging one additional
power for each cost.
-/

namespace CDS.StageBridge

/-- A base protocol for the full INDEX table. No bound on how the database
is computed is needed. The powers here have no extra logarithms. -/
def Base (e : ℝ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∃ (r a b : ℕ) (p : BitProtocol (Input n → Bool) n r a b),
      p.ConditionalErrors (fun x y => x y) (1 / 100) ∧
      (a : ℝ) ≤ C * (n + 1 : ℝ) ^ (e - 1) ∧
      (b : ℝ) ≤ C * (n + 1 : ℝ) ^ e ∧ (r : ℝ) ≤ C * (n + 1 : ℝ) ^ e

private theorem scale {n r a b C : ℕ} {e : ℝ} (he : 1 ≤ e)
    (ha : (a : ℝ) ≤ C * (n + 1 : ℝ) ^ (e - 1))
    (hb : (b : ℝ) ≤ C * (n + 1 : ℝ) ^ e) (hr : (r : ℝ) ≤ C * (n + 1 : ℝ) ^ e) :
    Costs (200 * (C + 1)) 0 (e + 1) n
      (40 * (n + 1) * r + 20 * (n + 1) + n + 1 + 2 * (40 * (n + 1) * a + 2))
      (2 * (40 * (n + 1) * a + 2)) (40 * (n + 1) * b + 40 * (n + 1) * a + 3) := by
  have hn : (1 : ℝ) ≤ n + 1 := by simp
  have ht := Real.one_le_rpow hn (sub_nonneg.mpr he)
  have heq : (n + 1 : ℝ) ^ e = (n + 1 : ℝ) ^ (e-1) * (n + 1) := by
    rw [← Real.rpow_add_one (by positivity), sub_add_cancel]
  have hi : (n + 1 : ℝ) ^ (e-1) ≤ (n + 1 : ℝ) ^ e :=
    Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have ht' := ht.trans hi
  have hna : (n + 1 : ℝ) * a ≤ C * (n + 1 : ℝ) ^ e := by
    rw [heq]
    refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (n + 1 : ℝ))).trans (le_of_eq ?_)
    ring
  have ha' := ha.trans (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (C : ℝ)))
  have ha'' := mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ (n + 1 : ℝ))
  have hb' := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n + 1 : ℝ))
  have hr' := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (n + 1 : ℝ))
  have hh := mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ (n + 1 : ℝ))
  have hpos : 0 ≤ (n + 1 : ℝ) * (C * (n + 1 : ℝ) ^ e) := by positivity
  unfold Costs
  rw [add_sub_cancel_right, Real.rpow_add_one (by positivity)]
  simp only [pow_zero,mul_one]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hna, ht', show 0 ≤ (C : ℝ) * (n + 1 : ℝ) ^ e by positivity]
  · linarith only [ha'', hb', hh, hn, hpos]
  · linarith only [ha'', hr', hh, hn, hpos]

/-- A single table suffices for its own conversion. This version does not
require the INDEX extension of the construction. -/
theorem forTable {n r a b C : ℕ} {e : ℝ} (he : 1 ≤ e)
    {X : Type} {f : X → Input n → Bool} (q : BitProtocol X n r a b)
    (hq : q.ConditionalErrors f (1 / 100))
    (ha : (a : ℝ) ≤ C * (n + 1 : ℝ) ^ (e - 1))
    (hb : (b : ℝ) ≤ C * (n + 1 : ℝ) ^ e)
    (hr : (r : ℝ) ≤ C * (n + 1 : ℝ) ^ e) :
    (q.Errors f (1 / 100) ∧ Costs (2 * C) 0 e n r a b) ∧
    ∃ (r' a' b' : ℕ) (p : BitProtocol X n r' a' b'), p.Perfect f ∧
      Costs (200 * (C + 1)) 0 (e + 1) n r' a' b' := by
  constructor
  · have hi : (n + 1 : ℝ) ^ (e - 1) ≤ (n + 1 : ℝ) ^ e :=
      Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)
    have ha' := ha.trans (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (C : ℝ)))
    refine ⟨hq.errors, ?_⟩
    unfold Costs
    simp only [pow_zero, mul_one]
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · linarith [Nat.cast_nonneg (α := ℝ) a]
    · linarith
    · linarith [Nat.cast_nonneg (α := ℝ) r]
  · have bits : q.Bits r a b := by
      simp [Protocol.Bits, Input, Nat.card_eq_fintype_card]
      exact ⟨inferInstance, inferInstance, inferInstance⟩
    obtain ⟨R, A, B, p', hp', hc⟩ := conditionalCompiler f q hq bits
    obtain ⟨enc⟩ := hc.encoding
    exact ⟨_, _, _, enc.encode p', enc.perfect hp', scale he ha hb hr⟩

/-- Pull back the INDEX protocol along x ↦ f x and invoke the conditional
compiler. All costs refer to bit strings, including the shared tape. -/
theorem lift {e : ℝ} (he : 1 ≤ e) (base : Base e) : Bounded e ∧ Perfect (e + 1) := by
  obtain ⟨C, h⟩ := base
  have pair (n : ℕ) (hn : 1 ≤ n) (X : Type) (f : X → Input n → Bool) :
      (∃ (r a b : ℕ) (p : BitProtocol X n r a b),
        p.Errors f (1 / 100) ∧ Costs (2 * C) 0 e n r a b) ∧
      ∃ (r a b : ℕ) (p : BitProtocol X n r a b),
        p.Perfect f ∧ Costs (200 * (C + 1)) 0 (e + 1) n r a b := by
    obtain ⟨r, a, b, p, hp, ha, hb, hr⟩ := h n hn
    let q : BitProtocol X n r a b :=
      ⟨fun x => p.alice (f x), p.bob, fun x => p.decode (f x)⟩
    have hq : q.ConditionalErrors f (1 / 100) :=
      ⟨fun x => hp.1 (f x), fun x => hp.2 (f x)⟩
    obtain ⟨h₁, h₂⟩ := forTable he q hq ha hb hr
    exact ⟨⟨r, a, b, q, h₁⟩, h₂⟩
  exact ⟨⟨_, fun n hn X f => (pair n hn X f).1⟩, ⟨_, fun n hn X f => (pair n hn X f).2⟩⟩

theorem staged : Base 2.499 → Bounded 2.499 ∧ Perfect 3.499 := by
  intro h
  rw [show (3.499 : ℝ) = 2.499 + 1 by norm_num]
  exact lift (by norm_num) h

private theorem absorb {u v : ℝ} (hu : u < v) (C k : ℕ) :
    ∃ D : ℕ, C ≤ D ∧ ∀ n : ℕ,
      C * (n + 1 : ℝ) ^ u * (Nat.log 2 (n+2) : ℝ)^k ≤ D * (n + 1 : ℝ) ^ v := by
  let t := (v - u) / (k + 1 : ℝ)
  have ht : 0 < t := div_pos (by linarith) (by positivity)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := (2:ℝ)^t / (t * Real.log 2)
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨D, hD⟩ := exists_nat_gt ((C:ℝ) * A^k)
  refine ⟨D+C, Nat.le_add_left _ _, ?_⟩
  intro n
  let L := Nat.log 2 (n+2)
  have hn : (1:ℝ) ≤ n+1 := by simp
  have hl : (L:ℝ) ≤ A * (n + 1 : ℝ)^t := by
    have hc : (2:ℝ)^L ≤ 2 * (n + 1 : ℝ) := by
      exact_mod_cast ((Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)).trans
        (by omega : n + 2 ≤ 2 * (n+1)))
    have hd := Real.rpow_le_rpow (by positivity) hc ht.le
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hd
    have he := Real.log_le_sub_one_of_pos
      (Real.rpow_pos_of_pos (by positivity : 0 < (2:ℝ)^L) t)
    rw [Real.log_rpow (by positivity), Real.log_pow] at he
    rw [show A = (2:ℝ)^t / (t * Real.log 2) by rfl, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    linarith
  have hk : u + t * (k : ℝ) ≤ v := by
    have hh : t * (k + 1 : ℝ) = v-u := div_mul_cancel₀ _ (by positivity)
    linarith
  calc
    _ ≤ (C : ℝ) * (n+1:ℝ)^u * (A * (n+1:ℝ)^t)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _) (by positivity)
    _ = (C:ℝ) * A^k * (n+1:ℝ) ^ (u + t * (k:ℝ)) := by
      rw [mul_pow, Real.rpow_add (by positivity), Real.rpow_mul_natCast (by positivity)]
      ring
    _ ≤ _ := by
      gcongr
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) C]

/-- A strict saving absorbs all fixed powers of the address logarithm. -/
theorem base_of_rate {g e : ℝ} (h : AtRate g) (hlt : 3 - 2*g < e) : Base e := by
  obtain ⟨C,k,protocol⟩ := h
  obtain ⟨D,hD,bound⟩ := absorb hlt C k
  refine ⟨D, ?_⟩
  intro n hn
  obtain ⟨r,a,b,p,hp,ha,hb,hr⟩ := protocol n hn (Input n → Bool) (fun x y => x y)
  refine ⟨r,a,b,p,hp,ha.trans ?_, ?_, hr.trans (bound n)⟩
  · exact mul_le_mul (by exact_mod_cast hD)
      (Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)) (by positivity) (by positivity)
  · exact (Nat.cast_le.mpr (Nat.le_add_left b a)).trans (hb.trans (bound n))

end CDS.StageBridge

end Part

/- Staged.Verified -/
section Part

/-!
# All eighteen columns and the resulting protocols

The kernel reduces a Boolean expression involving only integers and
finite lists. The soundness proof relates this check to the real-valued
inequalities. No external program or floating-point result is trusted.
-/

noncomputable section
namespace Staged
open Disclosure Finset
open scoped BigOperators Classical

def columns : List (ℕ × List Cell) :=
  [column0, column1, column2, column3, column4, column5, column6, column7, column8,
   column9, column10, column11, column12, column13, column14, column15, column16, column17]

theorem check_passes : Verify.inspectAll schedule [] rows columns = true := by
  decide +kernel

theorem schedule_certificate : Certificate schedule :=
  Verify.certificate_of_visits (xs:=rows) schedule_legal (Verify.inspectAll_sound check_passes)

end Staged

end

end Part

/- Original.LaterLog -/
section Part

/-!
# Lower dyadic bounds on binary logarithms

After removing an integral power of two, square the mantissa and round
it down. Only a lower bound is needed, so any discarded fraction is safe.
The schedule uses arguments between one and eight.
-/

namespace Original.Later.Binary
open Real

def S : ℕ := 1000000000000000000

def digit (x : ℕ) := if 4*S ≤ x then 2 else if 2*S ≤ x then 1 else 0
def step (x : ℕ) := min (4*S) (x^2 / (S * 2^(2*digit x)))

def bits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => digit x * 2^(n+1) + bits n (step x)

def T : ℕ := 2^30
def lower (a b : ℕ) := bits 30 (a*S / b)

lemma S_pos : 0 < S := by decide
lemma T_pos : 0 < T := by decide

lemma digit_bound {x : ℕ} (h : S ≤ x) : S * 2^(digit x) ≤ x := by
  unfold digit
  split_ifs <;> norm_num <;> omega

lemma step_bounds {x : ℕ} (h : S ≤ x) :
    S ≤ step x ∧ step x * (S * 2^(2*digit x)) ≤ x^2 := by
  have := S_pos
  unfold step
  refine ⟨le_min (by omega) ((Nat.le_div_iff_mul_le (by positivity)).mpr ?_),
    (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)⟩
  rw [mul_comm 2 (digit x), pow_mul]
  exact (show S * (S * (2^digit x)^2) = (S * 2^digit x)^2 by ring).trans_le
    (Nat.pow_le_pow_left (digit_bound h) _)

lemma log_two : logb 2 2 = 1 :=
  div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'

lemma step_log {x : ℕ} (h : S ≤ x) :
    logb 2 ((step x:ℝ)/S) + 2 * digit x ≤ 2 * logb 2 ((x:ℝ)/S) := by
  have hS := S_pos
  have hx := hS.trans_le h
  have hy := hS.trans_le (step_bounds h).1
  have hsq : (step x:ℝ) * (S * 2^(2*digit x)) ≤ (x:ℝ)^2 := by
    exact_mod_cast (step_bounds h).2
  have ht := (logb_le_logb (by norm_num : (1:ℝ)<2)
    (by positivity) (by positivity)).mpr hsq
  rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
    logb_pow, logb_pow, log_two] at ht
  rw [logb_div (by positivity) (by positivity), logb_div (by positivity) (by positivity)]
  push_cast at ht
  linarith only [ht]

lemma bits_le (n : ℕ) {x : ℕ} (h : S ≤ x) :
    (bits n x:ℝ) ≤ 2^n * logb 2 ((x:ℝ)/S) := by
  have hS := S_pos
  induction n generalizing x with
  | zero =>
    simp only [bits, Nat.cast_zero, pow_zero, one_mul]
    exact logb_nonneg (by norm_num) ((one_le_div (by positivity)).mpr (by exact_mod_cast h))
  | succ n ih =>
    rw [bits]
    push_cast
    rw [pow_succ]
    have hi := ih (step_bounds h).1
    have hs := mul_le_mul_of_nonneg_left (step_log h) (by positivity : 0 ≤ (2:ℝ)^n)
    linarith only [hi, hs]

lemma lower_le {a b : ℕ} (hb : 0 < b) (ha : b ≤ a) :
    (lower a b:ℝ)/T ≤ logb 2 ((a:ℝ)/b) := by
  have hS := S_pos
  have hT := T_pos
  have hs : S ≤ a*S/b := (Nat.le_div_iff_mul_le hb).mpr (by
    rw [mul_comm S]
    exact Nat.mul_le_mul_right _ ha)
  have hk := hS.trans_le hs
  have ha' := hb.trans_le ha
  have hq : ((a*S/b:ℕ):ℝ)/S ≤ (a:ℝ)/b := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (a*S) b
  have hl := (logb_le_logb (by norm_num : (1:ℝ)<2)
    (by positivity) (by positivity)).mpr hq
  refine le_trans ?_ hl
  rw [div_le_iff₀ (by positivity), mul_comm, T, lower]
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact bits_le 30 hs

end Original.Later.Binary

end Part

/- Bridge.Paper -/
section Part

/-!
# The paper's exact convention for powers and bit counts

The constructions work with n+1 to cover small inputs. At n ≥ 1 we
can replace n+1 by n with a constant independent of all inputs and
the predicate. The two rows can use the same positive constant.
-/

noncomputable section
namespace CDS.Paper

variable {e : ℝ} {C n r a b : ℕ}

private theorem normalize {x : ℝ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hxe : x ≤ e) :
    (C : ℝ) * (n + 1 : ℝ) ^ x ≤ (C : ℝ) * 2 ^ e * (n : ℝ) ^ x := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  calc
    _ ≤ (C : ℝ) * (2*n : ℝ) ^ x :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hx)
        (by positivity)
    _ = (C : ℝ) * 2 ^ x * (n : ℝ) ^ x := by
      rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hxe)
        (by positivity)) (by positivity)

theorem resources {L : ℝ} (hn : 1 ≤ n) (he : 1 ≤ e)
    (hL : (C:ℝ)*2^e ≤ L) (h : Costs C 0 e n r a b) :
    Resources L e n r a b := by
  obtain ⟨ha,hab,hr⟩ := h
  simp only [pow_zero,mul_one] at hab hr
  have u := (normalize (C:=C) hn (sub_nonneg.mpr he) (by linarith : e-1 ≤ e)).trans
    (mul_le_mul_of_nonneg_right hL (by positivity))
  have v := (normalize (C:=C) hn (zero_le_one.trans he) (le_refl e)).trans
    (mul_le_mul_of_nonneg_right hL (by positivity))
  exact ⟨ha.trans u, (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans (hab.trans v),
    hab.trans v, hr.trans v⟩

theorem upperAt (he : 1 ≤ e)
    (p : StageBridge.Bounded e ∧ StageBridge.Perfect (e+1)) : UpperAt e := by
  obtain ⟨⟨C,h⟩,⟨D,g⟩⟩ := p
  let L : ℝ := C*2^e + D*2^(e+1) + 1
  have hnC : (0:ℝ) ≤ C*2^e := by positivity
  have hnD : (0:ℝ) ≤ D*2^(e+1) := by positivity
  refine ⟨L, by unfold L; linarith, fun n hn X f => ?_⟩
  obtain ⟨r,a,b,p,hp,hc⟩ := h n hn X f
  obtain ⟨r',a',b',q,hq,hd⟩ := g n hn X f
  exact ⟨⟨r,a,b,p,hp,resources hn he (by unfold L; linarith) hc⟩,
    ⟨r',a',b',q,hq,resources hn (by linarith) (by unfold L; linarith) hd⟩⟩

end CDS.Paper

namespace Staged
open CDS.StageBridge Original.Later.Binary Real

private def G : ℕ := 2^275 * 3^202 * 5^48

private theorem growth_exact : growth schedule = G := by decide +kernel

theorem rate_eq : Bridge.Rates.rate schedule = paperRate := by
  have h : lengthRate schedule = 2814 := by decide +kernel
  rw [Bridge.Rates.rate, h, growth_exact, paperRate, logb, ← div_mul_eq_div_div]
  change log (G : ℝ) / ((2814:ℕ) * log 2) = log (G : ℝ) / (log 2 * 2814)
  rw [Nat.cast_ofNat, mul_comm (log 2)]

/-- Two lower approximations to binary logarithms near one avoid
raising very large integers to powers in the billions. -/
theorem rate_bounds :
    0.25110695582 < paperRate ∧ paperRate < 0.25110695583 := by
  have lo := lower_le (a:=G) (b:=2^706) (by decide +kernel) (by decide +kernel)
  have hi := lower_le (a:=2^707) (b:=G) (by decide +kernel) (by decide +kernel)
  have hG : 0 < (G:ℝ) := by exact_mod_cast (by decide +kernel : 0 < G)
  rw [show lower G (2^706) = 660322982 by decide +kernel, Nat.cast_pow, show ((2:ℕ):ℝ) = 2 by norm_num,
    logb_div hG.ne' (by positivity), logb_pow, log_two] at lo
  rw [show lower (2^707) G = 413418840 by decide +kernel, Nat.cast_pow, show ((2:ℕ):ℝ) = 2 by norm_num,
    logb_div (by positivity) hG.ne', logb_pow, log_two] at hi
  simp only [T, Nat.cast_pow, Nat.cast_ofNat] at lo hi
  change 0.25110695582 < logb 2 G / 2814 ∧ logb 2 G / 2814 < 0.25110695583
  constructor <;> linarith

theorem detailed : DetailedRate :=
  ⟨rate_bounds.1, rate_bounds.2, rate_eq ▸
    conditional_of_certificate schedule schedule_rates schedule_legal schedule_certificate⟩

end Staged

end

end Part

/- Campaign model and communication bound -/
open PolynomialPSM
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace CDS.Campaign

/-- Count a fiber using the exact convention of the campaign. -/
theorem count {α β : Type} [Fintype α] (f : α → β) (v : β) :
    fiberCount f v = Nat.card {r : α // f r = v} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

variable {n r a b : ℕ}

/-- Only the secret and its decoded value use a different bit representation.
The two inputs, the entire shared tape and both messages stay unchanged. -/
def protocol (p : BitProtocol (Bits n) n r a b) : CDSProtocol n n where
  seedBits := r
  aliceBits := a
  bobBits := b
  alice x s := p.alice x (if s then 1 else 0)
  bob := p.bob
  decode x y u v := decide (p.decode x y u v = 1)

theorem valid (p : BitProtocol (Bits n) n r a b) {g : Bits n → Bits n → Bool}
    (h : p.Perfect g) : (protocol p).Valid g := by
  constructor
  · intro x y s t hg
    change CDS.Input r at t
    change decide (p.decode x y (p.alice x (if s then 1 else 0) t) (p.bob y t) = 1) = s
    rw [h.1 x y hg]
    cases s <;> simp
  · intro x y hg v
    rw [count, count]
    exact h.2 x y hg v

/-- The certified strict lower bound on the growth rate leaves room for
the logarithmic factors even before the campaign's ε is added. -/
theorem upper : Paper.UpperAt 2.49778608836 := by
  obtain ⟨hl, _, h⟩ := Staged.detailed
  apply Paper.upperAt (by norm_num)
  exact StageBridge.lift (by norm_num) (StageBridge.base_of_rate h (by linarith))

end CDS.Campaign

end

theorem solution :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∀ g : Bits n → Bits n → Bool, ∃ p : CDSProtocol n n, p.Valid g ∧
        ((p.aliceBits + p.bobBits : ℕ) : ℝ) ≤
          (C : ℝ) * (n : ℝ) ^ ((3.49778608836 : ℝ) + ε) := by
  intro ε hε
  obtain ⟨C, hC, bound⟩ := CDS.Campaign.upper
  obtain ⟨K, hK⟩ := exists_nat_gt C
  refine ⟨K, ?_⟩
  intro n hn g
  obtain ⟨r, a, b, p, hp, _, _, hab, _⟩ := (bound n hn (Bits n) g).2
  refine ⟨CDS.Campaign.protocol p, CDS.Campaign.valid p hp, hab.trans ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  exact mul_le_mul hK.le
    (Real.rpow_le_rpow_of_exponent_le hn' (by linarith))
    (by positivity) (by positivity)
