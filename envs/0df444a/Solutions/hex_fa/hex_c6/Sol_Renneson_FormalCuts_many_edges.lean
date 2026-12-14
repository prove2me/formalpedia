-- Prove2me | solution 1 for Renneson.FormalCuts.many_edges
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:24:56.196475+00:00
-- url     : https://prove2.me/submissions/e104db32-08e2-45c9-b4d5-d2ea1180e116

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02
import Theorems.hex_01.hex_71.Thm_Renneson_FormalCuts_Four_certified

namespace Renneson

section -- FormalCuts.Prices
namespace FormalCuts

noncomputable section

def mu : ℝ := 968/100
def weight : ℝ := 57/10
def target : ℝ := 461/100

def V (x u : ℝ) : ℝ :=
  596/100 - 16*x + 33/2*x^2 + u*(-146/10 + 10*x + 5*x^2)

def A (x y : ℝ) : ℝ :=
  2196/100 - 65/2*(x+y) + 33/2*(x^2 + x*y + y^2)

def B (x : ℝ) : ℝ := (1-x)*(-146/10 + 10*x + 5*x^2)

def Q (x y u t : ℝ) : ℝ :=
  (x^2 - x*y + y - t)*V x u + (y^2 - x*y + x - t)*V y (-u)

def H (x y u : ℝ) : ℝ :=
  (x-y)*((1-x)*V x u - (1-y)*V y (-u))

def corr (x y t i : ℝ) : ℝ := (x-t)*(i-x) - (1-x)*(y-t)

def G4 (x y : ℝ) : ℝ := 40 * A x y - (B x + B y)^2

def G5 (x y u t : ℝ) : ℝ :=
  (1-t)^2 + (1/50 + (1+u)*x) *
  ((1-t)*(mu*t + weight*u^2 - target + 2*(1-2*t)*Q x y u t) - 20*(1-2*t)*t*u^2)

def G4pos : Prop := ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ G4 x y

def G5pos : Prop := ∀ x y u t : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    -1 ≤ u → u ≤ 1 → 0 ≤ t → t ≤ 1/2 → 0 ≤ G5 x y u t

theorem hdecomp (x y u : ℝ) :
    H x y u = - A x y * (x-y)^2 + u*(x-y)*(B x+B y) := by
  unfold H A B V
  ring

theorem hbound (x y u : ℝ) (hp : 0 ≤ G4 x y) : H x y u ≤ 10*u^2 := by
  have he : 40*(10*u^2 - H x y u) =
      (20*u-(x-y)*(B x+B y))^2 + G4 x y*(x-y)^2 := by
    rw [hdecomp]
    unfold G4
    ring
  have h : 0 ≤ (20*u-(x-y)*(B x+B y))^2 + G4 x y*(x-y)^2 := by positivity
  linarith only [he, h]

theorem correction (x y u t i : ℝ) :
    i * H x y u - (1-i) * Q x y u t =
    V x u * corr x y t i + V y (-u) * corr y x t i := by
  unfold H Q corr
  ring

def slack (u t : ℝ) : ℝ := mu*t + weight*u^2 - target

def extra (x y u t : ℝ) : ℝ :=
    (1-t)*(slack u t + 2*(1-2*t)*Q x y u t) - 20*(1-2*t)*t*u^2

def price (x y u e : ℝ) : ℝ := (e + max ((1+u)*x) ((1-u)*y))⁻¹

theorem price_pos {x y u e : ℝ} (hx : 0 ≤ x) (hu : -1 ≤ u) (he : 0 < e) :
    0 < price x y u e := by
  have hm : 0 ≤ max ((1+u)*x) ((1-u)*y) :=
    le_trans (mul_nonneg (by linarith : 0 ≤ 1+u) hx) (le_max_left _ _)
  unfold price
  positivity

theorem extra_swap (x y u t : ℝ) : extra y x (-u) t = extra x y u t := by
  unfold extra slack Q
  rw [neg_neg]
  ring

theorem nonedge_one {x y u t e : ℝ} (hx : 0 ≤ x) (hu : -1 ≤ u) (he : 0 < e)
    (he' : e ≤ 1/50) (hg : 0 ≤ G5 x y u t) :
    0 ≤ (1-t)^2 * (e+(1+u)*x)⁻¹ + extra x y u t := by
  have h : 0 ≤ (1+u)*x := mul_nonneg (by linarith) hx
  have hd : 0 < e+(1+u)*x := by positivity
  have hD : 0 < 1/50+(1+u)*x := by positivity
  have hi : 1 ≤ (1/50+(1+u)*x)*(e+(1+u)*x)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hd]
    linarith
  have hh := mul_le_mul_of_nonneg_left hi (sq_nonneg (1-t))
  apply nonneg_of_mul_nonneg_right _ hD
  change 0 ≤ (1-t)^2 + (1/50+(1+u)*x) * extra x y u t at hg
  linarith only [hh, hg]

theorem nonedge (hp : G5pos) {x y u t e : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hu : -1 ≤ u) (hu' : u ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (he : 0 < e) (he' : e ≤ 1/50) :
    0 ≤ (1-t)^2 * price x y u e + extra x y u t := by
  unfold price
  rcases le_total ((1-u)*y) ((1+u)*x) with h | h
  · rw [max_eq_left h]
    exact nonedge_one hx hu he he' (hp x y u t hx hx' hy hy' hu hu' ht ht')
  · rw [max_eq_right h, sub_eq_add_neg, ← extra_swap x y u t]
    exact nonedge_one hy (by linarith) he he'
      (hp y x (-u) t hy hy' hx hx' (by linarith) (by linarith) ht ht')

def coeff (u t : ℝ) : ℝ := 20*(1-2*t)*u^2 - (1-t)*slack u t

def term (x y u t i : ℝ) : ℝ := V x u * corr x y t i

theorem price_certificate (hp : G4pos) (hq : G5pos) {x y u t i e : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hu : -1 ≤ u) (hu' : u ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (he : 0 < e) (he' : e ≤ 1/50) (hi : 0 ≤ i) (hi' : i ≤ 1) :
    0 ≤ (1-t)^2 * ((1-i)*price x y u e + slack u t) +
        coeff u t * (i-t) -
        2*(1-2*t)*(1-t) * (term x y u t i + term y x (-u) t i) := by
  have h1 := mul_nonneg (sub_nonneg.mpr hi')
    (nonedge hq hx hx' hy hy' hu hu' ht ht' he he')
  have hv : 0 ≤ 1-2*t := by linarith
  have h2 := mul_nonneg
    (by have : 0 ≤ 1-t := by linarith
        positivity : 0 ≤ 2*(1-2*t)*(1-t)*i)
    (sub_nonneg.mpr (hbound x y u (hp x y hx hx' hy hy')))
  unfold term
  rw [← correction]
  unfold coeff
  unfold extra at h1
  linarith only [h1,h2]

open Finset
variable {α β : Type*} [Fintype α] [Fintype β]

theorem term_sum_zero (f : α → β → ℝ) (x : α → ℝ) (y : β → ℝ) (u t : ℝ)
    (hr : ∀ a, ∑ b, f a b = Fintype.card β * x a)
    (hm : ∑ b, y b = Fintype.card β * t) :
    ∑ a, ∑ b, term (x a) (y b) u t (f a b) = 0 := by
  apply sum_eq_zero
  intro a _
  simp only [term, corr, ← mul_sum, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul, hr, hm, sub_self, mul_zero]

/-- The expected inequality, written as an unnormalized sum. The entries may
even be arbitrary real weights in [0,1] with the given row and column means. -/
theorem graph_of_signs (hp : G4pos) (hq : G5pos)
    (f : α → β → ℝ) (x : α → ℝ) (y : β → ℝ) (u t e : ℝ)
    (hx : ∀ a, 0 ≤ x a) (hx' : ∀ a, x a ≤ 1) (hy : ∀ b, 0 ≤ y b) (hy' : ∀ b, y b ≤ 1)
    (hu : -1 ≤ u) (hu' : u ≤ 1) (ht : 0 ≤ t)
    (he : 0 < e) (he' : e ≤ 1/50)
    (hf : ∀ a b, 0 ≤ f a b) (hf' : ∀ a b, f a b ≤ 1)
    (hr : ∀ a, ∑ b, f a b = Fintype.card β * x a)
    (hc : ∀ b, ∑ a, f a b = Fintype.card α * y b)
    (hm : ∑ b, y b = Fintype.card β * t)
    (hm' : ∑ a, x a = Fintype.card α * t) :
    0 ≤ ∑ a, ∑ b, ((1-f a b)*price (x a) (y b) u e + slack u t) := by
  by_cases ht' : t ≤ 1/2
  · have hI : ∑ a, ∑ b, (f a b - t) = 0 := by
      simp only [sum_sub_distrib, hr, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hm']
      ring
    have hT := term_sum_zero f x y u t hr hm
    have hT' := term_sum_zero (fun b a => f a b) y x (-u) t hc hm'
    rw [sum_comm] at hT'
    have hz : 0 ≤ ∑ a, ∑ b, ((1-t)^2 * ((1-f a b)*price (x a) (y b) u e + slack u t) +
        coeff u t * (f a b-t) -
        2*(1-2*t)*(1-t) * (term (x a) (y b) u t (f a b) + term (y b) (x a) (-u) t (f a b))) := by
      apply sum_nonneg
      intro a _
      apply sum_nonneg
      intro b _
      exact price_certificate hp hq (hx a) (hx' a) (hy b) (hy' b)
        hu hu' ht ht' he he' (hf a b) (hf' a b)
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hT, hT',
      add_zero, mul_zero, sub_zero] at hz
    simp only [sum_sub_distrib] at hI
    rw [hI, mul_zero, add_zero] at hz
    rw [show (∑ a, ∑ b, ((1-f a b)*price (x a) (y b) u e + slack u t)) =
      (∑ a, ∑ b, (1-f a b)*price (x a) (y b) u e) + (∑ _a : α, ∑ _b : β, slack u t)
      by simp only [sum_add_distrib]]
    apply nonneg_of_mul_nonneg_right hz
    have : 0 < 1-t := by linarith
    positivity
  · have h : 0 ≤ slack u t := by
      unfold slack mu weight target
      linarith [sq_nonneg u]
    exact sum_nonneg fun a _ => sum_nonneg fun b _ =>
      add_nonneg (mul_nonneg (sub_nonneg.mpr (hf' a b)) (price_pos (hx a) hu he).le) h

end
end FormalCuts
end

section -- FormalCuts.BaseGraph
namespace FormalCuts
open Finset
noncomputable section

def imbalance (r s : ℝ) : ℝ := (s-r)/(r+s)

lemma weight_cost {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (l k : ℝ) :
    price (l/s) (k/r) (imbalance r s) (2/(r+s)) = cost (r+s) l k := by
  have hn : 0 < r+s := by positivity
  have hL : (1 + imbalance r s) * (l / s) = 2/(r+s)*l := by
    unfold imbalance
    field_simp
    ring
  have hR : (1 - imbalance r s) * (k / r) = 2/(r+s)*k := by
    unfold imbalance
    field_simp
    ring
  unfold price cost
  rw [hL, hR, ← mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2/(r+s)),
      ← mul_one_add, mul_inv, inv_div, div_eq_mul_inv (r+s) (2 * _), mul_inv]
  ring

variable {α β : Type*} [Fintype α] [Fintype β]

theorem finite_graph_bound (hp : G4pos) (hq : G5pos)
    (f : α → β → ℝ) (hf : ∀ a b, 0 ≤ f a b) (hf' : ∀ a b, f a b ≤ 1)
    {r s : ℝ} (er : r = Fintype.card α) (es : s = Fintype.card β)
    (hr : 0 < r) (hs : 0 < s) (hn : 100 ≤ r+s) :
    r*s*(target - weight*(imbalance r s)^2) ≤
      ∑ a, ∑ b, ((1-f a b)*cost (r+s) (∑ j, f a j) (∑ i, f i b) + mu * f a b) := by
  let L : α → ℝ := fun a => ∑ j, f a j
  let R : β → ℝ := fun b => ∑ i, f i b
  let x : α → ℝ := fun a => L a / s
  let y : β → ℝ := fun b => R b / r
  let t := (∑ a, L a)/(r*s)
  have nx (a) : 0 ≤ x a := div_nonneg (sum_nonneg fun b _ => hf a b) hs.le
  have ny (b) : 0 ≤ y b := div_nonneg (sum_nonneg fun a _ => hf a b) hr.le
  have ux (a) : x a ≤ 1 := by
    apply (div_le_one hs).mpr
    calc
      _ ≤ ∑ _ : β, (1 : ℝ) := sum_le_sum fun b _ => hf' a b
      _ = s := by simp [es]
  have uy (b) : y b ≤ 1 := by
    apply (div_le_one hr).mpr
    calc
      _ ≤ ∑ _ : α, (1 : ℝ) := sum_le_sum fun a _ => hf' a b
      _ = r := by simp [er]
  have un : -1 ≤ imbalance r s := by
    apply (le_div_iff₀ (by positivity : 0 < r+s)).mpr
    linarith
  have up : imbalance r s ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < r+s)).mpr
    linarith
  have nt : 0 ≤ t := div_nonneg
    (sum_nonneg fun a _ => sum_nonneg fun b _ => hf a b) (by positivity)
  have re (a) : (∑ b, f a b) = Fintype.card β * x a := by
    rw [← es]
    change L a = s * (L a / s)
    field_simp
  have ce (b) : (∑ a, f a b) = Fintype.card α * y b := by
    rw [← er]
    change R b = r * (R b / r)
    field_simp
  have ym : (∑ b, y b) = Fintype.card β * t := by
    simp only [y, t, ← sum_div, R, L, ← es]
    rw [sum_comm]
    field_simp
  have xm : (∑ a, x a) = Fintype.card α * t := by
    simp only [x, t, ← sum_div, ← er]
    field_simp
  have hc : 2/(r+s) ≤ 1/50 := by
    apply (div_le_iff₀ (by positivity : 0 < r+s)).mpr
    linarith
  have h := graph_of_signs hp hq f x y (imbalance r s) t (2/(r+s))
    nx ux ny uy un up nt (by positivity) hc hf hf' re ce ym xm
  have ht : r*s*t = ∑ a, ∑ b, f a b := by
    change r*s*((∑ a, L a)/(r*s)) = ∑ a, L a
    field_simp
  simp only [x, y, L, R, weight_cost hr hs, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← er, ← es, slack] at h
  simp only [sum_add_distrib, ← mul_sum]
  rw [← ht]
  linarith only [h]

theorem graph_finset_of_signs (hp : G4pos) (hq : G5pos)
    {α β : Type*} (S : Finset α) (T : Finset β)
    (f : α → β → ℝ) (hf : ∀ a ∈ S, ∀ b ∈ T, 0 ≤ f a b)
    (hf' : ∀ a ∈ S, ∀ b ∈ T, f a b ≤ 1) (n : ℝ)
    (he : n = S.card + (T.card : ℝ)) (hn : 100 ≤ n) :
    S.card*T.card*(target - weight*(imbalance S.card T.card)^2) ≤
      ∑ a ∈ S, ∑ b ∈ T, ((1-f a b)*cost n (∑ j ∈ T, f a j) (∑ i ∈ S, f i b) + mu * f a b) := by
  subst n
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  rcases T.eq_empty_or_nonempty with h' | h'
  · simp [h']
  have hr : 0 < (S.card : ℝ) := by exact_mod_cast h.card_pos
  have hs : 0 < (T.card : ℝ) := by exact_mod_cast h'.card_pos
  have hb := finite_graph_bound hp hq (fun a : S => fun b : T => f a b)
    (fun a b => hf a a.property b b.property) (fun a b => hf' a a.property b b.property)
    (by simp) (by simp) hr hs hn
  simp only [Finset.univ_eq_attach] at hb
  refine le_trans hb (le_of_eq ?_)
  conv => rhs; rw [← Finset.sum_attach S]
  refine sum_congr rfl fun a _ => ?_
  conv => rhs; rw [← Finset.sum_attach T]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.sum_attach T (f a), Finset.sum_attach S (fun i => f i b)]

end
end FormalCuts
end

section -- FormalCuts.Bernstein
namespace FormalCuts

variable {X : Type}

theorem cover {z : ℝ} (h : 0 ≤ z) (h' : z ≤ 1) :
    ∃ r : Bool, ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ z = step r w := by
  by_cases h0 : z ≤ 1/2
  · exact ⟨false, 2*z, by linarith, by linarith, by simp [step]⟩
  · exact ⟨true, 2*z-1, by linarith, by linarith, by simp [step]⟩

set_option maxHeartbeats 1500000

noncomputable def ev3 [AddCommMonoid X] (g : X →+ ℝ) (z : ℝ) : C3 X →+ ℝ where
  toFun p :=
    g p.1 * (1-z)^3 +
    g p.2.1 * z^1 * (1-z)^2 +
    g p.2.2.1 * z^2 * (1-z)^1 +
    g p.2.2.2 * z^3
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring

section
variable [AddCommMonoid X]

theorem ev3_check {positive : X → Bool} {g : X →+ ℝ}
    (h : ∀ a, positive a = true → 0 ≤ g a)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (p : C3 X) (hp : check3 positive p = true) :
    0 ≤ ev3 g z p := by
  simp only [check3, Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  have hq0 := h _ h0
  have hq1 := h _ h1
  have hq2 := h _ h2
  have hq3 := h _ h3
  have : 0 ≤ 1-z := sub_nonneg.mpr hz'
  simp only [ev3, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  positivity

theorem ev3_lift (g g' : X →+ ℝ) (f : X → X) (k z : ℝ)
    (h : ∀ a, g (f a) = k * g' a) (p : C3 X) :
    ev3 g z (lift3 f p) = k * ev3 g' z p := by
  simp only [lift3, ev3, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h]
  ring

theorem ev3_half (g : X →+ ℝ) (z : ℝ) (r : Bool) (p : C3 X) :
    ev3 g z (half3 r p) = 8 * ev3 g (step r z) p := by
  cases r <;>
    simp only [ev3, AddMonoidHom.coe_mk, ZeroHom.coe_mk, half3, step, map_add,
      Bool.false_eq_true, if_true, if_false, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] <;>
    ring
end

noncomputable def ev4 [AddCommMonoid X] (g : X →+ ℝ) (z : ℝ) : C4 X →+ ℝ where
  toFun p :=
    g p.1 * (1-z)^4 +
    g p.2.1 * z^1 * (1-z)^3 +
    g p.2.2.1 * z^2 * (1-z)^2 +
    g p.2.2.2.1 * z^3 * (1-z)^1 +
    g p.2.2.2.2 * z^4
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring

section
variable [AddCommMonoid X]

theorem ev4_check {positive : X → Bool} {g : X →+ ℝ}
    (h : ∀ a, positive a = true → 0 ≤ g a)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (p : C4 X) (hp : check4 positive p = true) :
    0 ≤ ev4 g z p := by
  simp only [check4, Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  have hq0 := h _ h0
  have hq1 := h _ h1
  have hq2 := h _ h2
  have hq3 := h _ h3
  have hq4 := h _ h4
  have : 0 ≤ 1-z := sub_nonneg.mpr hz'
  simp only [ev4, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  positivity

theorem ev4_lift (g g' : X →+ ℝ) (f : X → X) (k z : ℝ)
    (h : ∀ a, g (f a) = k * g' a) (p : C4 X) :
    ev4 g z (lift4 f p) = k * ev4 g' z p := by
  simp only [lift4, ev4, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h]
  ring

theorem ev4_half (g : X →+ ℝ) (z : ℝ) (r : Bool) (p : C4 X) :
    ev4 g z (half4 r p) = 16 * ev4 g (step r z) p := by
  cases r <;>
    simp only [ev4, AddMonoidHom.coe_mk, ZeroHom.coe_mk, half4, step, map_add,
      Bool.false_eq_true, if_true, if_false, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] <;>
    ring
end

noncomputable def ev5 [AddCommMonoid X] (g : X →+ ℝ) (z : ℝ) : C5 X →+ ℝ where
  toFun p :=
    g p.1 * (1-z)^5 +
    g p.2.1 * z^1 * (1-z)^4 +
    g p.2.2.1 * z^2 * (1-z)^3 +
    g p.2.2.2.1 * z^3 * (1-z)^2 +
    g p.2.2.2.2.1 * z^4 * (1-z)^1 +
    g p.2.2.2.2.2 * z^5
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring

section
variable [AddCommMonoid X]

theorem ev5_check {positive : X → Bool} {g : X →+ ℝ}
    (h : ∀ a, positive a = true → 0 ≤ g a)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (p : C5 X) (hp : check5 positive p = true) :
    0 ≤ ev5 g z p := by
  simp only [check5, Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  have hq0 := h _ h0
  have hq1 := h _ h1
  have hq2 := h _ h2
  have hq3 := h _ h3
  have hq4 := h _ h4
  have hq5 := h _ h5
  have : 0 ≤ 1-z := sub_nonneg.mpr hz'
  simp only [ev5, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  positivity

theorem ev5_lift (g g' : X →+ ℝ) (f : X → X) (k z : ℝ)
    (h : ∀ a, g (f a) = k * g' a) (p : C5 X) :
    ev5 g z (lift5 f p) = k * ev5 g' z p := by
  simp only [lift5, ev5, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h]
  ring

theorem ev5_half (g : X →+ ℝ) (z : ℝ) (r : Bool) (p : C5 X) :
    ev5 g z (half5 r p) = 32 * ev5 g (step r z) p := by
  cases r <;>
    simp only [ev5, AddMonoidHom.coe_mk, ZeroHom.coe_mk, half5, step, map_add,
      Bool.false_eq_true, if_true, if_false, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] <;>
    ring
end

abbrev C6 (X : Type) := X × X × X × X × X × X × X

def lift6 (f : X → X) (p : C6 X) : C6 X :=
    (f p.1,
      f p.2.1,
      f p.2.2.1,
      f p.2.2.2.1,
      f p.2.2.2.2.1,
      f p.2.2.2.2.2.1,
      f p.2.2.2.2.2.2)

def check6 (positive : X → Bool) (p : C6 X) : Bool :=
    positive p.1 && positive p.2.1 && positive p.2.2.1 && positive p.2.2.2.1 && positive p.2.2.2.2.1 && positive p.2.2.2.2.2.1 && positive p.2.2.2.2.2.2

def half6 [AddCommMonoid X] (r : Bool) (p : C6 X) : C6 X :=
  if r then
    (p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + p.2.2.2.2.2.2,
      (2 : ℕ) • p.2.1 + (4 : ℕ) • p.2.2.1 + (6 : ℕ) • p.2.2.2.1 + (8 : ℕ) • p.2.2.2.2.1 + (10 : ℕ) • p.2.2.2.2.2.1 + (12 : ℕ) • p.2.2.2.2.2.2,
      (4 : ℕ) • p.2.2.1 + (12 : ℕ) • p.2.2.2.1 + (24 : ℕ) • p.2.2.2.2.1 + (40 : ℕ) • p.2.2.2.2.2.1 + (60 : ℕ) • p.2.2.2.2.2.2,
      (8 : ℕ) • p.2.2.2.1 + (32 : ℕ) • p.2.2.2.2.1 + (80 : ℕ) • p.2.2.2.2.2.1 + (160 : ℕ) • p.2.2.2.2.2.2,
      (16 : ℕ) • p.2.2.2.2.1 + (80 : ℕ) • p.2.2.2.2.2.1 + (240 : ℕ) • p.2.2.2.2.2.2,
      (32 : ℕ) • p.2.2.2.2.2.1 + (192 : ℕ) • p.2.2.2.2.2.2,
      (64 : ℕ) • p.2.2.2.2.2.2)
  else
    ((64 : ℕ) • p.1,
      (192 : ℕ) • p.1 + (32 : ℕ) • p.2.1,
      (240 : ℕ) • p.1 + (80 : ℕ) • p.2.1 + (16 : ℕ) • p.2.2.1,
      (160 : ℕ) • p.1 + (80 : ℕ) • p.2.1 + (32 : ℕ) • p.2.2.1 + (8 : ℕ) • p.2.2.2.1,
      (60 : ℕ) • p.1 + (40 : ℕ) • p.2.1 + (24 : ℕ) • p.2.2.1 + (12 : ℕ) • p.2.2.2.1 + (4 : ℕ) • p.2.2.2.2.1,
      (12 : ℕ) • p.1 + (10 : ℕ) • p.2.1 + (8 : ℕ) • p.2.2.1 + (6 : ℕ) • p.2.2.2.1 + (4 : ℕ) • p.2.2.2.2.1 + (2 : ℕ) • p.2.2.2.2.2.1,
      p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + p.2.2.2.2.2.2)

noncomputable def ev6 [AddCommMonoid X] (g : X →+ ℝ) (z : ℝ) : C6 X →+ ℝ where
  toFun p :=
    g p.1 * (1-z)^6 +
    g p.2.1 * z^1 * (1-z)^5 +
    g p.2.2.1 * z^2 * (1-z)^4 +
    g p.2.2.2.1 * z^3 * (1-z)^3 +
    g p.2.2.2.2.1 * z^4 * (1-z)^2 +
    g p.2.2.2.2.2.1 * z^5 * (1-z)^1 +
    g p.2.2.2.2.2.2 * z^6
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring

section
variable [AddCommMonoid X]

theorem ev6_check {positive : X → Bool} {g : X →+ ℝ}
    (h : ∀ a, positive a = true → 0 ≤ g a)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (p : C6 X) (hp : check6 positive p = true) :
    0 ≤ ev6 g z p := by
  simp only [check6, Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  have hq0 := h _ h0
  have hq1 := h _ h1
  have hq2 := h _ h2
  have hq3 := h _ h3
  have hq4 := h _ h4
  have hq5 := h _ h5
  have hq6 := h _ h6
  have : 0 ≤ 1-z := sub_nonneg.mpr hz'
  simp only [ev6, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  positivity

theorem ev6_lift (g g' : X →+ ℝ) (f : X → X) (k z : ℝ)
    (h : ∀ a, g (f a) = k * g' a) (p : C6 X) :
    ev6 g z (lift6 f p) = k * ev6 g' z p := by
  simp only [lift6, ev6, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h]
  ring

theorem ev6_half (g : X →+ ℝ) (z : ℝ) (r : Bool) (p : C6 X) :
    ev6 g z (half6 r p) = 64 * ev6 g (step r z) p := by
  cases r <;>
    simp only [ev6, AddMonoidHom.coe_mk, ZeroHom.coe_mk, half6, step, map_add,
      Bool.false_eq_true, if_true, if_false, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] <;>
    ring
end

end FormalCuts
end

section -- FormalCuts.Two
namespace FormalCuts.Two

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

abbrev Net := (C6 (C6 ℤ))
noncomputable def evaluate (x y : ℝ) : Net →+ ℝ := (ev6 (ev6 (Int.castAddHom ℝ) y) x)
def positive : Net → Bool := (check6 (check6 (fun z : ℤ => decide (0 ≤ z))))

private theorem cast_pos (z : ℤ) (h : decide (0 ≤ z) = true) :
    0 ≤ Int.castAddHom ℝ z := by
  have hz : 0 ≤ z := of_decide_eq_true h
  change 0 ≤ (z : ℝ)
  exact_mod_cast hz

inductive Tree where
  | leaf
  | cut0 (l r : Tree)
  | cut1 (l r : Tree)

def verify : Tree → Net → Bool
  | .leaf, p => positive p
  | .cut0 l r, p => verify l ((half6 false) p) && verify r ((half6 true) p)
  | .cut1 l r, p => verify l ((lift6 (half6 false)) p) && verify r ((lift6 (half6 true)) p)

private theorem map0 (w y : ℝ) (b : Bool) (p : Net) :
    evaluate w y ((half6 b) p) =
    64 * evaluate (step b w) y p :=
  (ev6_half (ev6 (Int.castAddHom ℝ) y) w b) p

private theorem map1 (x w : ℝ) (b : Bool) (p : Net) :
    evaluate x w ((lift6 (half6 b)) p) =
    64 * evaluate x (step b w) p :=
  (ev6_lift (ev6 (Int.castAddHom ℝ) w) (ev6 (Int.castAddHom ℝ) (step b w)) (half6 b) 64 x (ev6_half (Int.castAddHom ℝ) w b)) p

theorem correct (tree : Tree) (p : Net) (h : verify tree p = true)
    (x y : ℝ) (h0 : 0 ≤ x) (h0' : x ≤ 1)
    (h1 : 0 ≤ y) (h1' : y ≤ 1) :
    0 ≤ evaluate x y p := by
  induction tree generalizing p x y with
  | leaf => exact (ev6_check (ev6_check cast_pos h1 h1') h0 h0') p h
  | cut0 l r il ir =>
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨b, w, hw, hw', hstep⟩ := cover h0 h0'
      rw [hstep]
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 64)
      rw [← map0]
      cases b
      · exact il _ h.1 w y hw hw' h1 h1'
      · exact ir _ h.2 w y hw hw' h1 h1'
  | cut1 l r il ir =>
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨b, w, hw, hw', hstep⟩ := cover h1 h1'
      rw [hstep]
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 64)
      rw [← map1]
      cases b
      · exact il _ h.1 x w h0 h0' hw hw'
      · exact ir _ h.2 x w h0 h0' hw hw'

end FormalCuts.Two
end

section -- FormalCuts.SignTwo
namespace FormalCuts.Two

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option linter.unnecessarySeqFocus false

def poly0 : (C6 ℤ) :=
    (644, 7280, 20811, 22174, 10321, 3578, 631)

theorem eq_poly0 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly0 =
    644 + (-1150)*y^3 + (-5929)*y^2 + 3416*y + (-625)*y^6 + (-1250)*y^5 + 5525*y^4 := by
  norm_num [poly0, ev6] <;> ring

def poly1 : (C6 ℤ) :=
    (7280, 50418, 113466, 94534, 30936, 16224, 5744)

theorem eq_poly1 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly1 =
    7280 + (-750)*y^3 + (-29424)*y^2 + 6738*y + (-3750)*y^6 + (-7500)*y^5 + 33150*y^4 := by
  norm_num [poly1, ev6] <;> ring

def poly2 : (C6 ℤ) :=
    (20811, 113466, 195730, 76730, -38820, 13876, 16976)

theorem eq_poly2 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly2 =
    20811 + 12250*y^3 + (-59435)*y^2 + (-11400)*y + (-9375)*y^6 + (-18750)*y^5 + 82875*y^4 := by
  norm_num [poly2, ev6] <;> ring

def poly3 : (C6 ℤ) :=
    (22174, 94534, 76730, -162690, -225220, -20076, 25584)

theorem eq_poly3 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly3 =
    22174 + 32250*y^3 + (-63330)*y^2 + (-38510)*y + (-12500)*y^6 + (-25000)*y^5 + 110500*y^4 := by
  norm_num [poly3, ev6] <;> ring

def poly4 : (C6 ℤ) :=
    (10321, 30936, -38820, -225220, -205320, -1764, 28396)

theorem eq_poly4 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly4 =
    10321 + 33000*y^3 + (-38685)*y^2 + (-30990)*y + (-9375)*y^6 + (-18750)*y^5 + 82875*y^4 := by
  norm_num [poly4, ev6] <;> ring

def poly5 : (C6 ℤ) :=
    (3578, 16224, 13876, -20076, -1764, 45052, 21760)

theorem eq_poly5 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly5 =
    3578 + 15100*y^3 + (-13574)*y^2 + (-5244)*y + (-3750)*y^6 + (-7500)*y^5 + 33150*y^4 := by
  norm_num [poly5, ev6] <;> ring

def poly6 : (C6 ℤ) :=
    (631, 5744, 16976, 25584, 28396, 21760, 6460)

theorem eq_poly6 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly6 =
    631 + 2500*y^3 + (-2279)*y^2 + 1958*y + (-625)*y^6 + (-1250)*y^5 + 5525*y^4 := by
  norm_num [poly6, ev6] <;> ring

def poly : (C6 (C6 ℤ)) :=
    (poly0, poly1, poly2, poly3, poly4, poly5, poly6)

theorem eq_poly (x y : ℝ) :
    (ev6 (ev6 (Int.castAddHom ℝ) y) x) poly =
    25 * G4 x y := by
  change (ev6 (Int.castAddHom ℝ) y) poly0 * (1-x)^6 +
      (ev6 (Int.castAddHom ℝ) y) poly1 * x^1 * (1-x)^5 +
      (ev6 (Int.castAddHom ℝ) y) poly2 * x^2 * (1-x)^4 +
      (ev6 (Int.castAddHom ℝ) y) poly3 * x^3 * (1-x)^3 +
      (ev6 (Int.castAddHom ℝ) y) poly4 * x^4 * (1-x)^2 +
      (ev6 (Int.castAddHom ℝ) y) poly5 * x^5 * (1-x)^1 +
      (ev6 (Int.castAddHom ℝ) y) poly6 * x^6 = _
  rw [eq_poly0, eq_poly1, eq_poly2, eq_poly3, eq_poly4, eq_poly5, eq_poly6]
  unfold G4 A B
  ring

def witness : Tree :=
    (.cut0 (.cut1 .leaf (.cut1 .leaf .leaf)) (.cut1 (.cut0 .leaf .leaf) (.cut0 (.cut1 (.cut0 (.cut1 .leaf .leaf) .leaf) .leaf) .leaf)))

set_option maxHeartbeats 100000000 in
theorem certified : verify witness poly = true := by decide +kernel

theorem sign : G4pos := by
  intro x y hx hx' hy hy'
  have h := correct _ _ certified x y hx hx' hy hy'
  unfold evaluate at h
  rw [eq_poly] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num : (0 : ℝ) < 25)

end FormalCuts.Two
end

section -- FormalCuts.Four
namespace FormalCuts.Four

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable def evaluate (x y a v : ℝ) : Net →+ ℝ := (ev5 (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) x)

private theorem cast_pos (z : ℤ) (h : decide (0 ≤ z) = true) :
    0 ≤ Int.castAddHom ℝ z := by
  have hz : 0 ≤ z := of_decide_eq_true h
  change 0 ≤ (z : ℝ)
  exact_mod_cast hz

private theorem map0 (w y a v : ℝ) (b : Bool) (p : Net) :
    evaluate w y a v ((half5 b) p) =
    32 * evaluate (step b w) y a v p :=
  (ev5_half (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) w b) p

private theorem map1 (x w a v : ℝ) (b : Bool) (p : Net) :
    evaluate x w a v ((lift5 (half4 b)) p) =
    16 * evaluate x (step b w) a v p :=
  (ev5_lift (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) w) (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) (step b w)) (half4 b) 16 x (ev4_half (ev3 (ev3 (Int.castAddHom ℝ) v) a) w b)) p

private theorem map2 (x y w v : ℝ) (b : Bool) (p : Net) :
    evaluate x y w v ((lift5 (lift4 (half3 b))) p) =
    8 * evaluate x y (step b w) v p :=
  (ev5_lift (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) w) y) (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) (step b w)) y) (lift4 (half3 b)) 8 x (ev4_lift (ev3 (ev3 (Int.castAddHom ℝ) v) w) (ev3 (ev3 (Int.castAddHom ℝ) v) (step b w)) (half3 b) 8 y (ev3_half (ev3 (Int.castAddHom ℝ) v) w b))) p

private theorem map3 (x y a w : ℝ) (b : Bool) (p : Net) :
    evaluate x y a w ((lift5 (lift4 (lift3 (half3 b)))) p) =
    8 * evaluate x y a (step b w) p :=
  (ev5_lift (ev4 (ev3 (ev3 (Int.castAddHom ℝ) w) a) y) (ev4 (ev3 (ev3 (Int.castAddHom ℝ) (step b w)) a) y) (lift4 (lift3 (half3 b))) 8 x (ev4_lift (ev3 (ev3 (Int.castAddHom ℝ) w) a) (ev3 (ev3 (Int.castAddHom ℝ) (step b w)) a) (lift3 (half3 b)) 8 y (ev3_lift (ev3 (Int.castAddHom ℝ) w) (ev3 (Int.castAddHom ℝ) (step b w)) (half3 b) 8 a (ev3_half (Int.castAddHom ℝ) w b)))) p

theorem correct (tree : Tree) (p : Net) (h : verify tree p = true)
    (x y a v : ℝ) (h0 : 0 ≤ x) (h0' : x ≤ 1)
    (h1 : 0 ≤ y) (h1' : y ≤ 1)
    (h2 : 0 ≤ a) (h2' : a ≤ 1)
    (h3 : 0 ≤ v) (h3' : v ≤ 1) :
    0 ≤ evaluate x y a v p := by
  induction tree generalizing p x y a v with
  | leaf => exact (ev5_check (ev4_check (ev3_check (ev3_check cast_pos h3 h3') h2 h2') h1 h1') h0 h0') p h
  | cut0 l r il ir =>
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨b, w, hw, hw', hstep⟩ := cover h0 h0'
      rw [hstep]
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 32)
      rw [← map0]
      cases b
      · exact il _ h.1 w y a v hw hw' h1 h1' h2 h2' h3 h3'
      · exact ir _ h.2 w y a v hw hw' h1 h1' h2 h2' h3 h3'
  | cut1 l r il ir =>
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨b, w, hw, hw', hstep⟩ := cover h1 h1'
      rw [hstep]
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 16)
      rw [← map1]
      cases b
      · exact il _ h.1 x w a v h0 h0' hw hw' h2 h2' h3 h3'
      · exact ir _ h.2 x w a v h0 h0' hw hw' h2 h2' h3 h3'
  | cut2 l r il ir =>
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨b, w, hw, hw', hstep⟩ := cover h2 h2'
      rw [hstep]
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 8)
      rw [← map2]
      cases b
      · exact il _ h.1 x y w v h0 h0' h1 h1' hw hw' h3 h3'
      · exact ir _ h.2 x y w v h0 h0' h1 h1' hw hw' h3 h3'
  | cut3 l r il ir =>
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨b, w, hw, hw', hstep⟩ := cover h3 h3'
      rw [hstep]
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 8)
      rw [← map3]
      cases b
      · exact il _ h.1 x y a w h0 h0' h1 h1' h2 h2' hw hw'
      · exact ir _ h.2 x y a w h0 h0' h1 h1' h2 h2' hw hw'

end FormalCuts.Four
end

section -- FormalCuts.SignFour
namespace FormalCuts.Four

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option linter.unnecessarySeqFocus false

theorem eq_poly000 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly000 =
    4016*v^2 + 1917*v + 1192*v^3 + 3093 := by
  norm_num [poly000, ev3] <;> ring

theorem eq_poly001 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly001 =
    4048*v^2 + 11471*v + 3576*v^3 + 6999 := by
  norm_num [poly001, ev3] <;> ring

theorem eq_poly002 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly002 =
    4048*v^2 + 11471*v + 3576*v^3 + 6999 := by
  norm_num [poly002, ev3] <;> ring

theorem eq_poly003 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly003 =
    4016*v^2 + 1917*v + 1192*v^3 + 3093 := by
  norm_num [poly003, ev3] <;> ring

theorem eq_poly00 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly00 =
    8000*a^2*v^2 + (-5720)*a^2*v + (-8000)*a*v^2 + 5720*a*v + 4016*v^2 + 1917*v + 1192*v^3 + 2280*a^2 + (-2280)*a + 3093 := by
  change (ev3 (Int.castAddHom ℝ) v) poly000 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly001 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly002 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly003 * a^3 = _
  rw [eq_poly000, eq_poly001, eq_poly002, eq_poly003]
  ring

theorem eq_poly010 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly010 =
    20176*v^2 + 12380*v + 4168*v^3 + 12372 := by
  norm_num [poly010, ev3] <;> ring

theorem eq_poly011 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly011 =
    22688*v^2 + 56180*v + 10504*v^3 + 27996 := by
  norm_num [poly011, ev3] <;> ring

theorem eq_poly012 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly012 =
    16848*v^2 + 52340*v + 8504*v^3 + 27996 := by
  norm_num [poly012, ev3] <;> ring

theorem eq_poly013 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly013 =
    14336*v^2 + 8540*v + 2168*v^3 + 12372 := by
  norm_num [poly013, ev3] <;> ring

theorem eq_poly01 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly01 =
    32000*a^2*v^2 + (-22880)*a^2*v + (-37840)*a*v^2 + 19040*a*v + 20176*v^2 + 12380*v + 4168*v^3 + (-2000)*a*v^3 + 9120*a^2 + (-9120)*a + 12372 := by
  change (ev3 (Int.castAddHom ℝ) v) poly010 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly011 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly012 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly013 * a^3 = _
  rw [eq_poly010, eq_poly011, eq_poly012, eq_poly013]
  ring

theorem eq_poly020 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly020 =
    34704*v^2 + 21760*v + 7502*v^3 + 18558 := by
  norm_num [poly020, ev3] <;> ring

theorem eq_poly021 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly021 =
    44432*v^2 + 94920*v + 15506*v^3 + 41994 := by
  norm_num [poly021, ev3] <;> ring

theorem eq_poly022 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly022 =
    32752*v^2 + 90240*v + 8506*v^3 + 41994 := by
  norm_num [poly022, ev3] <;> ring

theorem eq_poly023 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly023 =
    23024*v^2 + 17080*v + 502*v^3 + 18558 := by
  norm_num [poly023, ev3] <;> ring

theorem eq_poly02 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly02 =
    48000*a^2*v^2 + (-34320)*a^2*v + (-59680)*a*v^2 + 29640*a*v + 34704*v^2 + 21760*v + 7502*v^3 + (-7000)*a*v^3 + 13680*a^2 + (-13680)*a + 18558 := by
  change (ev3 (Int.castAddHom ℝ) v) poly020 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly021 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly022 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly023 * a^3 = _
  rw [eq_poly020, eq_poly021, eq_poly022, eq_poly023]
  ring

theorem eq_poly030 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly030 =
    23744*v^2 + 12848*v + 7268*v^3 + 12372 := by
  norm_num [poly030, ev3] <;> ring

theorem eq_poly031 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly031 =
    29392*v^2 + 59584*v + 13804*v^3 + 27996 := by
  norm_num [poly031, ev3] <;> ring

theorem eq_poly032 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly032 =
    19552*v^2 + 57744*v + 5804*v^3 + 27996 := by
  norm_num [poly032, ev3] <;> ring

theorem eq_poly033 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly033 =
    13904*v^2 + 11008*v + (-732)*v^3 + 12372 := by
  norm_num [poly033, ev3] <;> ring

theorem eq_poly03 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly03 =
    32000*a^2*v^2 + (-22880)*a^2*v + (-41840)*a*v^2 + 21040*a*v + 23744*v^2 + 12848*v + 7268*v^3 + (-8000)*a*v^3 + 9120*a^2 + (-9120)*a + 12372 := by
  change (ev3 (Int.castAddHom ℝ) v) poly030 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly031 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly032 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly033 * a^3 = _
  rw [eq_poly030, eq_poly031, eq_poly032, eq_poly033]
  ring

theorem eq_poly040 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly040 =
    9500*v^2 + 5851*v + 2742*v^3 + 3093 := by
  norm_num [poly040, ev3] <;> ring

theorem eq_poly041 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly041 =
    14500*v^2 + 20273*v + 5226*v^3 + 6999 := by
  norm_num [poly041, ev3] <;> ring

theorem eq_poly042 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly042 =
    8500*v^2 + 17273*v + 2226*v^3 + 6999 := by
  norm_num [poly042, ev3] <;> ring

theorem eq_poly043 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly043 =
    3500*v^2 + 2851*v + (-258)*v^3 + 3093 := by
  norm_num [poly043, ev3] <;> ring

theorem eq_poly04 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly04 =
    8000*a^2*v^2 + (-5720)*a^2*v + (-14000)*a*v^2 + 2720*a*v + 9500*v^2 + 5851*v + 2742*v^3 + (-3000)*a*v^3 + 2280*a^2 + (-2280)*a + 3093 := by
  change (ev3 (Int.castAddHom ℝ) v) poly040 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly041 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly042 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly043 * a^3 = _
  rw [eq_poly040, eq_poly041, eq_poly042, eq_poly043]
  ring

theorem eq_poly0 (y a v : ℝ) :
    (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly0 =
    8000*a^2*v^2 + (-5720)*a^2*v + (-8000)*a*v^2 + 5720*a*v + (-5840)*y*a*v^2 + (-3840)*y*a*v + 4016*v^2 + 1917*v + 4112*y*v^2 + 4712*y*v + (-4000)*y^3*a*v^2 + (-4000)*y^3*a*v + 5840*y^2*a*v^2 + 6840*y^2*a*v + 1192*v^3 + (-2000)*y^4*a*v^2 + (-2000)*y^4*a*v + (-1200)*y^3*v^2 + (-1200)*y^3*v + (-1000)*y^2*a*v^3 + (-1728)*y^2*v^2 + (-3878)*y^2*v + (-2000)*y*a*v^3 + 2280*a^2 + (-2280)*a + 4300*y^4*v^2 + 4300*y^4*v + 2150*y^2*v^3 + (-600)*y*v^3 + 3093 := by
  change (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly00 * (1-y)^4 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly01 * y^1 * (1-y)^3 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly02 * y^2 * (1-y)^2 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly03 * y^3 * (1-y)^1 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly04 * y^4 = _
  rw [eq_poly00, eq_poly01, eq_poly02, eq_poly03, eq_poly04]
  ring

theorem eq_poly100 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly100 =
    18352*v^2 + 10457*v + 3360*v^3 + 15465 := by
  norm_num [poly100, ev3] <;> ring

theorem eq_poly101 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly101 =
    172496*v^2 + (-244489)*v + 131280*v^3 + 94295 := by
  norm_num [poly101, ev3] <;> ring

theorem eq_poly102 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly102 =
    (-470064)*v^2 + 23051*v + 252480*v^3 + (-74405) := by
  norm_num [poly102, ev3] <;> ring

theorem eq_poly103 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly103 =
    175792*v^2 + (-294003)*v + 124560*v^3 + 74765 := by
  norm_num [poly103, ev3] <;> ring

theorem eq_poly10 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly10 =
    (-760000)*a^2*v^2 + 543400*a^2*v + 117440*a*v^2 + (-275860)*a*v + 18352*v^2 + 10457*v + 121200*a*v^3 + 3360*v^3 + 800000*a^3*v^2 + (-572000)*a^3*v + 228000*a^3 + (-216600)*a^2 + 47900*a + 15465 := by
  change (ev3 (Int.castAddHom ℝ) v) poly100 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly101 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly102 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly103 * a^3 = _
  rw [eq_poly100, eq_poly101, eq_poly102, eq_poly103]
  ring

theorem eq_poly110 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly110 =
    85184*v^2 + 56604*v + 10440*v^3 + 61860 := by
  norm_num [poly110, ev3] <;> ring

theorem eq_poly111 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly111 =
    1107312*v^2 + (-481628)*v + 446120*v^3 + 377180 := by
  norm_num [poly111, ev3] <;> ring

theorem eq_poly112 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly112 =
    (-1664928)*v^2 + 656532*v + 660920*v^3 + (-297620) := by
  norm_num [poly112, ev3] <;> ring

theorem eq_poly113 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly113 =
    512944*v^2 + (-1093236)*v + 225240*v^3 + 299060 := by
  norm_num [poly113, ev3] <;> ring

theorem eq_poly11 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly11 =
    (-3624000)*a^2*v^2 + 1789600*a^2*v + 851760*a*v^2 + (-651440)*a*v + 85184*v^2 + 56604*v + 414800*a*v^3 + 10440*v^3 + (-200000)*a^2*v^3 + 3200000*a^3*v^2 + (-2288000)*a^3*v + 912000*a^3 + (-866400)*a^2 + 191600*a + 61860 := by
  change (ev3 (Int.castAddHom ℝ) v) poly110 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly111 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly112 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly113 * a^3 = _
  rw [eq_poly110, eq_poly111, eq_poly112, eq_poly113]
  ring

theorem eq_poly120 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly120 =
    142300*v^2 + 93180*v + 21910*v^3 + 92790 := by
  norm_num [poly120, ev3] <;> ring

theorem eq_poly121 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly121 =
    2135940*v^2 + (-371220)*v + 792930*v^3 + 565770 := by
  norm_num [poly121, ev3] <;> ring

theorem eq_poly122 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly122 =
    (-1883020)*v^2 + 1770420*v + 820130*v^3 + (-446430) := by
  norm_num [poly122, ev3] <;> ring

theorem eq_poly123 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly123 =
    923340*v^2 + (-1197180)*v + 49110*v^3 + 448590 := by
  norm_num [poly123, ev3] <;> ring

theorem eq_poly12 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly12 =
    (-5728000)*a^2*v^2 + 2792400*a^2*v + 1709040*a*v^2 + (-650760)*a*v + 142300*v^2 + 93180*v + 727200*a*v^3 + 21910*v^3 + (-700000)*a^2*v^3 + 4800000*a^3*v^2 + (-3432000)*a^3*v + 1368000*a^3 + (-1299600)*a^2 + 287400*a + 92790 := by
  change (ev3 (Int.castAddHom ℝ) v) poly120 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly121 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly122 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly123 * a^3 = _
  rw [eq_poly120, eq_poly121, eq_poly122, eq_poly123]
  ring

theorem eq_poly130 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly130 =
    92156*v^2 + 48076*v + 25940*v^3 + 61860 := by
  norm_num [poly130, ev3] <;> ring

theorem eq_poly131 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly131 =
    1471028*v^2 + (-444412)*v + 772620*v^3 + 377180 := by
  norm_num [poly131, ev3] <;> ring

theorem eq_poly132 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly132 =
    (-1358412)*v^2 + 956548*v + 667420*v^3 + (-297620) := by
  norm_num [poly132, ev3] <;> ring

theorem eq_poly133 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly133 =
    462716*v^2 + (-838964)*v + (-79260)*v^3 + 299060 := by
  norm_num [poly133, ev3] <;> ring

theorem eq_poly13 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly13 =
    (-4024000)*a^2*v^2 + 1989600*a^2*v + 1194560*a*v^2 + (-588640)*a*v + 92156*v^2 + 48076*v + 694800*a*v^3 + 25940*v^3 + (-800000)*a^2*v^3 + 3200000*a^3*v^2 + (-2288000)*a^3*v + 912000*a^3 + (-866400)*a^2 + 191600*a + 61860 := by
  change (ev3 (Int.castAddHom ℝ) v) poly130 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly131 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly132 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly133 * a^3 = _
  rw [eq_poly130, eq_poly131, eq_poly132, eq_poly133]
  ring

theorem eq_poly140 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly140 =
    38188*v^2 + 22543*v + 11110*v^3 + 15465 := by
  norm_num [poly140, ev3] <;> ring

theorem eq_poly141 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly141 =
    754404*v^2 + 174169*v + 294530*v^3 + 94295 := by
  norm_num [poly141, ev3] <;> ring

theorem eq_poly142 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly142 =
    34244*v^2 + 524109*v + 255730*v^3 + (-74405) := by
  norm_num [poly142, ev3] <;> ring

theorem eq_poly143 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly143 =
    118028*v^2 + (-199517)*v + (-27690)*v^3 + 74765 := by
  norm_num [poly143, ev3] <;> ring

theorem eq_poly14 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly14 =
    (-1360000)*a^2*v^2 + 243400*a^2*v + 639840*a*v^2 + 106540*a*v + 38188*v^2 + 22543*v + 261200*a*v^3 + 11110*v^3 + (-300000)*a^2*v^3 + 800000*a^3*v^2 + (-572000)*a^3*v + 228000*a^3 + (-216600)*a^2 + 47900*a + 15465 := by
  change (ev3 (Int.castAddHom ℝ) v) poly140 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly141 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly142 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly143 * a^3 = _
  rw [eq_poly140, eq_poly141, eq_poly142, eq_poly143]
  ring

theorem eq_poly1 (y a v : ℝ) :
    (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly1 =
    (-760000)*a^2*v^2 + 543400*a^2*v + 117440*a*v^2 + (-275860)*a*v + (-584000)*y*a^2*v^2 + (-384000)*y*a^2*v + 382000*y*a*v^2 + 452000*y*a*v + 18352*v^2 + 10457*v + 11776*y*v^2 + 14776*y*v + 121200*a*v^3 + (-400000)*y^3*a^2*v^2 + (-400000)*y^3*a^2*v + (-138000)*y^3*a*v^2 + (-138000)*y^3*a*v + 584000*y^2*a^2*v^2 + 684000*y^2*a^2*v + (-141600)*y^2*a*v^2 + (-351600)*y^2*a*v + 3360*v^3 + (-200000)*y^4*a^2*v^2 + (-200000)*y^4*a^2*v + 420000*y^4*a*v^2 + 420000*y^4*a*v + (-10300)*y^3*v^2 + (-10300)*y^3*v + (-100000)*y^2*a^2*v^3 + 210000*y^2*a*v^3 + (-3140)*y^2*v^2 + (-13890)*y^2*v + (-200000)*y*a^2*v^3 + (-70000)*y*a*v^3 + 800000*a^3*v^2 + (-572000)*a^3*v + 228000*a^3 + (-216600)*a^2 + 47900*a + 21500*y^4*v^2 + 21500*y^4*v + 10750*y^2*v^3 + (-3000)*y*v^3 + 15465 := by
  change (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly10 * (1-y)^4 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly11 * y^1 * (1-y)^3 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly12 * y^2 * (1-y)^2 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly13 * y^3 * (1-y)^1 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly14 * y^4 = _
  rw [eq_poly10, eq_poly11, eq_poly12, eq_poly13, eq_poly14]
  ring

theorem eq_poly200 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly200 =
    37360*v^2 + 25620*v + 2670*v^3 + 30930 := by
  norm_num [poly200, ev3] <;> ring

theorem eq_poly201 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly201 =
    483200*v^2 + (-1003420)*v + 233810*v^3 + 307190 := by
  norm_num [poly201, ev3] <;> ring

theorem eq_poly202 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly202 =
    (-1681680)*v^2 + 531100*v + 659610*v^3 + (-367610) := by
  norm_num [poly202, ev3] <;> ring

theorem eq_poly203 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly203 =
    1072480*v^2 + (-727860)*v + 428470*v^3 + 268130 := by
  norm_num [poly203, ev3] <;> ring

theorem eq_poly20 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly20 =
    (-2536000)*a^2*v^2 + 2614800*a^2*v + 371120*a*v^2 + (-1080280)*a*v + 37360*v^2 + 25620*v + 200000*a^2*v^3 + 225800*a*v^3 + 2670*v^3 + 3200000*a^3*v^2 + (-2288000)*a^3*v + 912000*a^3 + (-889200)*a^2 + 214400*a + 30930 := by
  change (ev3 (Int.castAddHom ℝ) v) poly200 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly201 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly202 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly203 * a^3 = _
  rw [eq_poly200, eq_poly201, eq_poly202, eq_poly203]
  ring

theorem eq_poly210 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly210 =
    162924*v^2 + 121964*v + 4680*v^3 + 123720 := by
  norm_num [poly210, ev3] <;> ring

theorem eq_poly211 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly211 =
    2679252*v^2 + (-2989228)*v + 657240*v^3 + 1228760 := by
  norm_num [poly211, ev3] <;> ring

theorem eq_poly212 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly212 =
    (-7610268)*v^2 + 2578852*v + 1300440*v^3 + (-1470440) := by
  norm_num [poly212, ev3] <;> ring

theorem eq_poly213 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly213 =
    2673404*v^2 + (-3461956)*v + 647880*v^3 + 1072520 := by
  norm_num [poly213, ev3] <;> ring

theorem eq_poly21 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly21 =
    (-12480000)*a^2*v^2 + 8923200*a^2*v + 2190480*a*v^2 + (-3355120)*a*v + 162924*v^2 + 121964*v + 643200*a*v^3 + 4680*v^3 + 12800000*a^3*v^2 + (-9152000)*a^3*v + 3648000*a^3 + (-3556800)*a^2 + 857600*a + 123720 := by
  change (ev3 (Int.castAddHom ℝ) v) poly210 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly211 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly212 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly213 * a^3 = _
  rw [eq_poly210, eq_poly211, eq_poly212, eq_poly213]
  ring

theorem eq_poly220 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly220 =
    269332*v^2 + 195392*v + 19520*v^3 + 185580 := by
  norm_num [poly220, ev3] <;> ring

theorem eq_poly221 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly221 =
    5077916*v^2 + (-3922304)*v + 1483360*v^3 + 1843140 := by
  norm_num [poly221, ev3] <;> ring

theorem eq_poly222 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly222 =
    (-10340164)*v^2 + 5586016*v + 1308160*v^3 + (-2205660) := by
  norm_num [poly222, ev3] <;> ring

theorem eq_poly223 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly223 =
    4051252*v^2 + (-4024288)*v + (-155680)*v^3 + 1608780 := by
  norm_num [poly223, ev3] <;> ring

theorem eq_poly22 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly22 =
    (-19688000)*a^2*v^2 + 14016800*a^2*v + 4269920*a*v^2 + (-4508480)*a*v + 269332*v^2 + 195392*v + (-1600000)*a^2*v^3 + 1424800*a*v^3 + 19520*v^3 + 19200000*a^3*v^2 + (-13728000)*a^3*v + 5472000*a^3 + (-5335200)*a^2 + 1286400*a + 185580 := by
  change (ev3 (Int.castAddHom ℝ) v) poly220 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly221 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly222 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly223 * a^3 = _
  rw [eq_poly220, eq_poly221, eq_poly222, eq_poly223]
  ring

theorem eq_poly230 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly230 =
    170132*v^2 + 98172*v + 35680*v^3 + 123720 := by
  norm_num [poly230, ev3] <;> ring

theorem eq_poly231 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly231 =
    3021276*v^2 + (-3920204)*v + 1930240*v^3 + 1228760 := by
  norm_num [poly231, ev3] <;> ring

theorem eq_poly232 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly232 =
    (-7947844)*v^2 + 2188276*v + 1353440*v^3 + (-1470440) := by
  norm_num [poly232, ev3] <;> ring

theorem eq_poly233 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly233 =
    2001012*v^2 + (-2945348)*v + (-541120)*v^3 + 1072520 := by
  norm_num [poly233, ev3] <;> ring

theorem eq_poly23 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly23 =
    (-13480000)*a^2*v^2 + 10323200*a^2*v + 2510880*a*v^2 + (-4214720)*a*v + 170132*v^2 + 98172*v + (-2400000)*a^2*v^3 + 1823200*a*v^3 + 35680*v^3 + 12800000*a^3*v^2 + (-9152000)*a^3*v + 3648000*a^3 + (-3556800)*a^2 + 857600*a + 123720 := by
  change (ev3 (Int.castAddHom ℝ) v) poly230 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly231 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly232 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly233 * a^3 = _
  rw [eq_poly230, eq_poly231, eq_poly232, eq_poly233]
  ring

theorem eq_poly240 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly240 =
    69364*v^2 + 42124*v + 18170*v^3 + 30930 := by
  norm_num [poly240, ev3] <;> ring

theorem eq_poly241 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly241 =
    1968412*v^2 + (-154708)*v + 870310*v^3 + 307190 := by
  norm_num [poly241, ev3] <;> ring

theorem eq_poly242 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly242 =
    (-807268)*v^2 + 1379012*v + 686110*v^3 + (-367610) := by
  norm_num [poly242, ev3] <;> ring

theorem eq_poly243 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly243 =
    493684*v^2 + (-712156)*v + (-166030)*v^3 + 268130 := by
  norm_num [poly243, ev3] <;> ring

theorem eq_poly24 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly24 =
    (-4536000)*a^2*v^2 + 1814800*a^2*v + 1760320*a*v^2 + (-281080)*a*v + 69364*v^2 + 42124*v + (-1000000)*a^2*v^3 + 815800*a*v^3 + 18170*v^3 + 3200000*a^3*v^2 + (-2288000)*a^3*v + 912000*a^3 + (-889200)*a^2 + 214400*a + 30930 := by
  change (ev3 (Int.castAddHom ℝ) v) poly240 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly241 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly242 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly243 * a^3 = _
  rw [eq_poly240, eq_poly241, eq_poly242, eq_poly243]
  ring

theorem eq_poly2 (y a v : ℝ) :
    (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly2 =
    (-2536000)*a^2*v^2 + 2614800*a^2*v + 371120*a*v^2 + (-1080280)*a*v + (-2336000)*y*a^2*v^2 + (-1536000)*y*a^2*v + 706000*y*a*v^2 + 966000*y*a*v + 37360*v^2 + 25620*v + 13484*y*v^2 + 19484*y*v + 200000*a^2*v^3 + 225800*a*v^3 + (-1400000)*y^3*a^2*v^2 + (-1400000)*y^3*a^2*v + (-942000)*y^3*a*v^2 + (-942000)*y^3*a*v + 2536000*y^2*a^2*v^2 + 2936000*y^2*a^2*v + (-74800)*y^2*a*v^2 + (-924800)*y^2*a*v + 2670*v^3 + (-800000)*y^4*a^2*v^2 + (-800000)*y^4*a^2*v + 1700000*y^4*a*v^2 + 1700000*y^4*a*v + (-29200)*y^3*v^2 + (-29200)*y^3*v + (-400000)*y^2*a^2*v^3 + 850000*y^2*a*v^3 + 4720*y^2*v^2 + (-16780)*y^2*v + (-800000)*y*a^2*v^3 + (-260000)*y*a*v^3 + 3200000*a^3*v^2 + (-2288000)*a^3*v + 912000*a^3 + (-889200)*a^2 + 214400*a + 43000*y^4*v^2 + 43000*y^4*v + 21500*y^2*v^3 + (-6000)*y*v^3 + 30930 := by
  change (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly20 * (1-y)^4 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly21 * y^1 * (1-y)^3 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly22 * y^2 * (1-y)^2 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly23 * y^3 * (1-y)^1 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly24 * y^4 = _
  rw [eq_poly20, eq_poly21, eq_poly22, eq_poly23, eq_poly24]
  ring

theorem eq_poly300 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly300 =
    36928*v^2 + 28088*v + (-230)*v^3 + 30930 := by
  norm_num [poly300, ev3] <;> ring

theorem eq_poly301 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly301 =
    854704*v^2 + (-1144016)*v + 64510*v^3 + 425790 := by
  norm_num [poly301, ev3] <;> ring

theorem eq_poly302 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly302 =
    (-1953376)*v^2 + 1470504*v + 829710*v^3 + (-586410) := by
  norm_num [poly302, ev3] <;> ring

theorem eq_poly303 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly303 =
    2028848*v^2 + (-789392)*v + 764970*v^3 + 386730 := by
  norm_num [poly303, ev3] <;> ring

theorem eq_poly30 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly30 =
    (-3552000)*a^2*v^2 + 3842800*a^2*v + 743920*a*v^2 + (-1228280)*a*v + 36928*v^2 + 28088*v + 700000*a^2*v^3 + 65200*a*v^3 + (-230)*v^3 + 4800000*a^3*v^2 + (-3432000)*a^3*v + 1368000*a^3 + (-1345200)*a^2 + 333000*a + 30930 := by
  change (ev3 (Int.castAddHom ℝ) v) poly300 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly301 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly302 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly303 * a^3 = _
  rw [eq_poly300, eq_poly301, eq_poly302, eq_poly303]
  ring

theorem eq_poly310 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly310 =
    156328*v^2 + 126968*v + (-6920)*v^3 + 123720 := by
  norm_num [poly310, ev3] <;> ring

theorem eq_poly311 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly311 =
    3960264*v^2 + (-3636616)*v + (-139960)*v^3 + 1703160 := by
  norm_num [poly311, ev3] <;> ring

theorem eq_poly312 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly312 =
    (-10460456)*v^2 + 5213064*v + 1340840*v^3 + (-2345640) := by
  norm_num [poly312, ev3] <;> ring

theorem eq_poly313 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly313 =
    4935608*v^2 + (-4751352)*v + 1473880*v^3 + 1546920 := by
  norm_num [poly313, ev3] <;> ring

theorem eq_poly31 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly31 =
    (-17912000)*a^2*v^2 + 12867200*a^2*v + 3491280*a*v^2 + (-4017520)*a*v + 156328*v^2 + 126968*v + 1600000*a^2*v^3 + (-119200)*a*v^3 + (-6920)*v^3 + 19200000*a^3*v^2 + (-13728000)*a^3*v + 5472000*a^3 + (-5380800)*a^2 + 1332000*a + 123720 := by
  change (ev3 (Int.castAddHom ℝ) v) poly310 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly311 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly312 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly313 * a^3 = _
  rw [eq_poly310, eq_poly311, eq_poly312, eq_poly313]
  ring

theorem eq_poly320 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly320 =
    263136*v^2 + 206596*v + 2120*v^3 + 185580 := by
  norm_num [poly320, ev3] <;> ring

theorem eq_poly321 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly321 =
    7483328*v^2 + (-4659492)*v + 537560*v^3 + 2554740 := by
  norm_num [poly321, ev3] <;> ring

theorem eq_poly322 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly322 =
    (-14142752)*v^2 + 10310028*v + 1068760*v^3 + (-3518460) := by
  norm_num [poly322, ev3] <;> ring

theorem eq_poly323 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly323 =
    7437056*v^2 + (-5415884)*v + 533320*v^3 + 2320380 := by
  norm_num [poly323, ev3] <;> ring

theorem eq_poly32 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly32 =
    (-28320000)*a^2*v^2 + 20248800*a^2*v + 6693920*a*v^2 + (-5279280)*a*v + 263136*v^2 + 206596*v + 531200*a*v^3 + 2120*v^3 + 28800000*a^3*v^2 + (-20592000)*a^3*v + 8208000*a^3 + (-8071200)*a^2 + 1998000*a + 185580 := by
  change (ev3 (Int.castAddHom ℝ) v) poly320 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly321 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly322 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly323 * a^3 = _
  rw [eq_poly320, eq_poly321, eq_poly322, eq_poly323]
  ring

theorem eq_poly330 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly330 =
    167200*v^2 + 106840*v + 24080*v^3 + 123720 := by
  norm_num [poly330, ev3] <;> ring

theorem eq_poly331 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly331 =
    4353280*v^2 + (-5136600)*v + 1753040*v^3 + 1703160 := by
  norm_num [poly331, ev3] <;> ring

theorem eq_poly332 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly332 =
    (-10707040)*v^2 + 4873480*v + 1433840*v^3 + (-2345640) := by
  norm_num [poly332, ev3] <;> ring

theorem eq_poly333 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly333 =
    4306880*v^2 + (-3611080)*v + (-295120)*v^3 + 1546920 := by
  norm_num [poly333, ev3] <;> ring

theorem eq_poly33 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly33 =
    (-18912000)*a^2*v^2 + 15467200*a^2*v + 3851680*a*v^2 + (-5457120)*a*v + 167200*v^2 + 106840*v + (-2000000)*a^2*v^3 + 1680800*a*v^3 + 24080*v^3 + 19200000*a^3*v^2 + (-13728000)*a^3*v + 5472000*a^3 + (-5380800)*a^2 + 1332000*a + 123720 := by
  change (ev3 (Int.castAddHom ℝ) v) poly330 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly331 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly332 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly333 * a^3 = _
  rw [eq_poly330, eq_poly331, eq_poly332, eq_poly333]
  ring

theorem eq_poly340 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly340 =
    66464*v^2 + 42124*v + 15270*v^3 + 30930 := by
  norm_num [poly340, ev3] <;> ring

theorem eq_poly341 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly341 =
    2664512*v^2 + (-280708)*v + 1011010*v^3 + 425790 := by
  norm_num [poly341, ev3] <;> ring

theorem eq_poly342 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly342 =
    (-1022368)*v^2 + 2355012*v + 876210*v^3 + (-586410) := by
  norm_num [poly342, ev3] <;> ring

theorem eq_poly343 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly343 =
    1179584*v^2 + (-754156)*v + (-119530)*v^3 + 386730 := by
  norm_num [poly343, ev3] <;> ring

theorem eq_poly34 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly34 =
    (-6152000)*a^2*v^2 + 3042800*a^2*v + 2465120*a*v^2 + (-407080)*a*v + 66464*v^2 + 42124*v + (-1100000)*a^2*v^3 + 965200*a*v^3 + 15270*v^3 + 4800000*a^3*v^2 + (-3432000)*a^3*v + 1368000*a^3 + (-1345200)*a^2 + 333000*a + 30930 := by
  change (ev3 (Int.castAddHom ℝ) v) poly340 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly341 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly342 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly343 * a^3 = _
  rw [eq_poly340, eq_poly341, eq_poly342, eq_poly343]
  ring

theorem eq_poly3 (y a v : ℝ) :
    (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly3 =
    (-3552000)*a^2*v^2 + 3842800*a^2*v + 743920*a*v^2 + (-1228280)*a*v + (-3704000)*y*a^2*v^2 + (-2504000)*y*a^2*v + 515600*y*a*v^2 + 895600*y*a*v + 36928*v^2 + 28088*v + 8616*y*v^2 + 14616*y*v + 700000*a^2*v^3 + 65200*a*v^3 + (-1800000)*y^3*a^2*v^2 + (-1800000)*y^3*a^2*v + (-2038000)*y^3*a*v^2 + (-2038000)*y^3*a*v + 4104000*y^2*a^2*v^2 + 4704000*y^2*a^2*v + 683600*y^2*a*v^2 + (-596400)*y^2*a*v + (-230)*v^3 + (-1200000)*y^4*a^2*v^2 + (-1200000)*y^4*a^2*v + 2560000*y^4*a*v^2 + 2560000*y^4*a*v + (-37800)*y^3*v^2 + (-37800)*y^3*v + (-600000)*y^2*a^2*v^3 + 1280000*y^2*a*v^3 + 15720*y^2*v^2 + (-5780)*y^2*v + (-1200000)*y*a^2*v^3 + (-380000)*y*a*v^3 + 4800000*a^3*v^2 + (-3432000)*a^3*v + 1368000*a^3 + (-1345200)*a^2 + 333000*a + 43000*y^4*v^2 + 43000*y^4*v + 21500*y^2*v^3 + (-6000)*y*v^3 + 30930 := by
  change (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly30 * (1-y)^4 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly31 * y^1 * (1-y)^3 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly32 * y^2 * (1-y)^2 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly33 * y^3 * (1-y)^1 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly34 * y^4 = _
  rw [eq_poly30, eq_poly31, eq_poly32, eq_poly33, eq_poly34]
  ring

theorem eq_poly400 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly400 =
    17404*v^2 + 13859*v + (-990)*v^3 + 15465 := by
  norm_num [poly400, ev3] <;> ring

theorem eq_poly401 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly401 =
    418452*v^2 + (-824183)*v + (-65170)*v^3 + 272195 := by
  norm_num [poly401, ev3] <;> ring

theorem eq_poly402 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly402 =
    (-1391308)*v^2 + 753457*v + 672630*v^3 + (-402605) := by
  norm_num [poly402, ev3] <;> ring

theorem eq_poly403 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly403 =
    1407644*v^2 + (-696501)*v + 736810*v^3 + 252665 := by
  norm_num [poly403, ev3] <;> ring

theorem eq_poly40 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly40 =
    (-2176000)*a^2*v^2 + 2443400*a^2*v + 366240*a*v^2 + (-865760)*a*v + 17404*v^2 + 13859*v + 800000*a^2*v^3 + (-62200)*a*v^3 + (-990)*v^3 + 3200000*a^3*v^2 + (-2288000)*a^3*v + 912000*a^3 + (-900600)*a^2 + 225800*a + 15465 := by
  change (ev3 (Int.castAddHom ℝ) v) poly400 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly401 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly402 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly403 * a^3 = _
  rw [eq_poly400, eq_poly401, eq_poly402, eq_poly403]
  ring

theorem eq_poly410 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly410 =
    72940*v^2 + 61760*v + (-6960)*v^3 + 61860 := by
  norm_num [poly410, ev3] <;> ring

theorem eq_poly411 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly411 =
    1924180*v^2 + (-2787360)*v + (-519680)*v^3 + 1088780 := by
  norm_num [poly411, ev3] <;> ring

theorem eq_poly412 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly412 =
    (-8010460)*v^2 + 1877600*v + 1381520*v^3 + (-1610420) := by
  norm_num [poly412, ev3] <;> ring

theorem eq_poly413 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly413 =
    2938300*v^2 + (-4425280)*v + 1894240*v^3 + 1010660 := by
  norm_num [poly413, ev3] <;> ring

theorem eq_poly41 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly41 =
    (-11640000)*a^2*v^2 + 7637600*a^2*v + 1705360*a*v^2 + (-2972640)*a*v + 72940*v^2 + 61760*v + 2400000*a^2*v^3 + (-498800)*a*v^3 + (-6960)*v^3 + 12800000*a^3*v^2 + (-9152000)*a^3*v + 3648000*a^3 + (-3602400)*a^2 + 903200*a + 61860 := by
  change (ev3 (Int.castAddHom ℝ) v) poly410 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly411 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly412 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly413 * a^3 = _
  rw [eq_poly410, eq_poly411, eq_poly412, eq_poly413]
  ring

theorem eq_poly420 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly420 =
    127756*v^2 + 104736*v + (-4190)*v^3 + 92790 := by
  norm_num [poly420, ev3] <;> ring

theorem eq_poly421 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly421 =
    4297908*v^2 + (-3268152)*v + (-280770)*v^3 + 1633170 := by
  norm_num [poly421, ev3] <;> ring

theorem eq_poly422 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly422 =
    (-10715452)*v^2 + 4737888*v + 1451030*v^3 + (-2415630) := by
  norm_num [poly422, ev3] <;> ring

theorem eq_poly423 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly423 =
    4314396*v^2 + (-5617224)*v + 1727610*v^3 + 1515990 := by
  norm_num [poly423, ev3] <;> ring

theorem eq_poly42 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly42 =
    (-18928000)*a^2*v^2 + 11588400*a^2*v + 3914640*a*v^2 + (-3582360)*a*v + 127756*v^2 + 104736*v + 2000000*a^2*v^3 + (-268200)*a*v^3 + (-4190)*v^3 + 19200000*a^3*v^2 + (-13728000)*a^3*v + 5472000*a^3 + (-5403600)*a^2 + 1354800*a + 92790 := by
  change (ev3 (Int.castAddHom ℝ) v) poly420 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly421 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly422 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly423 * a^3 = _
  rw [eq_poly420, eq_poly421, eq_poly422, eq_poly423]
  ring

theorem eq_poly430 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly430 =
    83108*v^2 + 56428*v + 8540*v^3 + 61860 := by
  norm_num [poly430, ev3] <;> ring

theorem eq_poly431 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly431 =
    2645484*v^2 + (-3322556)*v + 736820*v^3 + 1088780 := by
  norm_num [poly431, ev3] <;> ring

theorem eq_poly432 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly432 =
    (-7598356)*v^2 + 2223204*v + 1448020*v^3 + (-1610420) := by
  norm_num [poly432, ev3] <;> ring

theorem eq_poly433 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly433 =
    2639268*v^2 + (-3549812)*v + 719740*v^3 + 1010660 := by
  norm_num [poly433, ev3] <;> ring

theorem eq_poly43 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly43 =
    (-12640000)*a^2*v^2 + 9037600*a^2*v + 2396160*a*v^2 + (-3491840)*a*v + 83108*v^2 + 56428*v + 711200*a*v^3 + 8540*v^3 + 12800000*a^3*v^2 + (-9152000)*a^3*v + 3648000*a^3 + (-3602400)*a^2 + 903200*a + 61860 := by
  change (ev3 (Int.castAddHom ℝ) v) poly430 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly431 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly432 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly433 * a^3 = _
  rw [eq_poly430, eq_poly431, eq_poly432, eq_poly433]
  ring

theorem eq_poly440 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly440 =
    32388*v^2 + 21093*v + 6760*v^3 + 15465 := by
  norm_num [poly440, ev3] <;> ring

theorem eq_poly441 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly441 =
    1627804*v^2 + (-243081)*v + 563080*v^3 + 272195 := by
  norm_num [poly441, ev3] <;> ring

theorem eq_poly442 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly442 =
    (-817556)*v^2 + 1293959*v + 705880*v^3 + (-402605) := by
  norm_num [poly442, ev3] <;> ring

theorem eq_poly443 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly443 =
    787028*v^2 + (-729867)*v + 149560*v^3 + 252665 := by
  norm_num [poly443, ev3] <;> ring

theorem eq_poly44 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly44 =
    (-3976000)*a^2*v^2 + 1843400*a^2*v + 1530640*a*v^2 + (-306360)*a*v + 32388*v^2 + 21093*v + (-400000)*a^2*v^3 + 542800*a*v^3 + 6760*v^3 + 3200000*a^3*v^2 + (-2288000)*a^3*v + 912000*a^3 + (-900600)*a^2 + 225800*a + 15465 := by
  change (ev3 (Int.castAddHom ℝ) v) poly440 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly441 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly442 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly443 * a^3 = _
  rw [eq_poly440, eq_poly441, eq_poly442, eq_poly443]
  ring

theorem eq_poly4 (y a v : ℝ) :
    (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly4 =
    (-2176000)*a^2*v^2 + 2443400*a^2*v + 366240*a*v^2 + (-865760)*a*v + (-2936000)*y*a^2*v^2 + (-2136000)*y*a^2*v + 240400*y*a*v^2 + 490400*y*a*v + 17404*v^2 + 13859*v + 3324*y*v^2 + 6324*y*v + 800000*a^2*v^3 + (-62200)*a*v^3 + (-1000000)*y^3*a^2*v^2 + (-1000000)*y^3*a^2*v + (-1782000)*y^3*a*v^2 + (-1782000)*y^3*a*v + 2936000*y^2*a^2*v^2 + 3336000*y^2*a^2*v + 996000*y^2*a*v^2 + 141000*y^2*a*v + (-990)*v^3 + (-800000)*y^4*a^2*v^2 + (-800000)*y^4*a^2*v + 1710000*y^4*a*v^2 + 1710000*y^4*a*v + (-23200)*y^3*v^2 + (-23200)*y^3*v + (-400000)*y^2*a^2*v^3 + 855000*y^2*a*v^3 + 13360*y^2*v^2 + 2610*y^2*v + (-800000)*y*a^2*v^3 + (-250000)*y*a*v^3 + 3200000*a^3*v^2 + (-2288000)*a^3*v + 912000*a^3 + (-900600)*a^2 + 225800*a + 21500*y^4*v^2 + 21500*y^4*v + 10750*y^2*v^3 + (-3000)*y*v^3 + 15465 := by
  change (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly40 * (1-y)^4 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly41 * y^1 * (1-y)^3 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly42 * y^2 * (1-y)^2 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly43 * y^3 * (1-y)^1 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly44 * y^4 = _
  rw [eq_poly40, eq_poly41, eq_poly42, eq_poly43, eq_poly44]
  ring

theorem eq_poly500 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly500 =
    3500*v^2 + 2851*v + (-258)*v^3 + 3093 := by
  norm_num [poly500, ev3] <;> ring

theorem eq_poly501 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly501 =
    108500*v^2 + (-197627)*v + (-23574)*v^3 + 66299 := by
  norm_num [poly501, ev3] <;> ring

theorem eq_poly502 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly502 =
    14500*v^2 + 462473*v + 253626*v^3 + (-102401) := by
  norm_num [poly502, ev3] <;> ring

theorem eq_poly503 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly503 =
    709500*v^2 + 90951*v + 276942*v^3 + 62393 := by
  norm_num [poly503, ev3] <;> ring

theorem eq_poly50 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly50 =
    (-192000)*a^2*v^2 + 866280*a^2*v + 98000*a*v^2 + (-206180)*a*v + 3500*v^2 + 2851*v + 300000*a^2*v^3 + (-22800)*a*v^3 + (-258)*v^3 + 800000*a^3*v^2 + (-572000)*a^3*v + 228000*a^3 + (-225720)*a^2 + 57020*a + 3093 := by
  change (ev3 (Int.castAddHom ℝ) v) poly500 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly501 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly502 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly503 * a^3 = _
  rw [eq_poly500, eq_poly501, eq_poly502, eq_poly503]
  ring

theorem eq_poly510 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly510 =
    14528*v^2 + 12532*v + (-1632)*v^3 + 12372 := by
  norm_num [poly510, ev3] <;> ring

theorem eq_poly511 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly511 =
    478544*v^2 + (-682164)*v + (-158096)*v^3 + 265196 := by
  norm_num [poly511, ev3] <;> ring

theorem eq_poly512 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly512 =
    (-838496)*v^2 + 1279196*v + 688704*v^3 + (-409604) := by
  norm_num [poly512, ev3] <;> ring

theorem eq_poly513 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly513 =
    1897488*v^2 + (-314108)*v + 845168*v^3 + 249572 := by
  norm_num [poly513, ev3] <;> ring

theorem eq_poly51 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly51 =
    (-1752000)*a^2*v^2 + 2681120*a^2*v + 434960*a*v^2 + (-719760)*a*v + 14528*v^2 + 12532*v + 1000000*a^2*v^3 + (-153200)*a*v^3 + (-1632)*v^3 + 3200000*a^3*v^2 + (-2288000)*a^3*v + 912000*a^3 + (-902880)*a^2 + 228080*a + 12372 := by
  change (ev3 (Int.castAddHom ℝ) v) poly510 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly511 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly512 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly513 * a^3 = _
  rw [eq_poly510, eq_poly511, eq_poly512, eq_poly513]
  ring

theorem eq_poly520 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly520 =
    26356*v^2 + 22112*v + (-1198)*v^3 + 18558 := by
  norm_num [poly520, ev3] <;> ring

theorem eq_poly521 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly521 =
    1180988*v^2 + (-684824)*v + (-112394)*v^3 + 397794 := by
  norm_num [poly521, ev3] <;> ring

theorem eq_poly522 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly522 =
    (-1037092)*v^2 + 2293696*v + 878806*v^3 + (-614406) := by
  norm_num [poly522, ev3] <;> ring

theorem eq_poly523 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly523 =
    2608276*v^2 + (-431368)*v + 990002*v^3 + 374358 := by
  norm_num [poly523, ev3] <;> ring

theorem eq_poly52 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly52 =
    (-3320000)*a^2*v^2 + 3729680*a^2*v + 1101920*a*v^2 + (-751160)*a*v + 26356*v^2 + 22112*v + 1100000*a^2*v^3 + (-108800)*a*v^3 + (-1198)*v^3 + 4800000*a^3*v^2 + (-3432000)*a^3*v + 1368000*a^3 + (-1354320)*a^2 + 342120*a + 18558 := by
  change (ev3 (Int.castAddHom ℝ) v) poly520 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly521 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly522 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly523 * a^3 = _
  rw [eq_poly520, eq_poly521, eq_poly522, eq_poly523]
  ring

theorem eq_poly530 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly530 =
    17628*v^2 + 12532*v + 1468*v^3 + 12372 := by
  norm_num [poly530, ev3] <;> ring

theorem eq_poly531 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly531 =
    791844*v^2 + (-682164)*v + 155204*v^3 + 265196 := by
  norm_num [poly531, ev3] <;> ring

theorem eq_poly532 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly532 =
    (-821196)*v^2 + 1279196*v + 706004*v^3 + (-409604) := by
  norm_num [poly532, ev3] <;> ring

theorem eq_poly533 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly533 =
    1604588*v^2 + (-314108)*v + 552268*v^3 + 249572 := by
  norm_num [poly533, ev3] <;> ring

theorem eq_poly53 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly53 =
    (-2352000)*a^2*v^2 + 2681120*a^2*v + 738960*a*v^2 + (-719760)*a*v + 17628*v^2 + 12532*v + 400000*a^2*v^3 + 150800*a*v^3 + 1468*v^3 + 3200000*a^3*v^2 + (-2288000)*a^3*v + 912000*a^3 + (-902880)*a^2 + 228080*a + 12372 := by
  change (ev3 (Int.castAddHom ℝ) v) poly530 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly531 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly532 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly533 * a^3 = _
  rw [eq_poly530, eq_poly531, eq_poly532, eq_poly533]
  ring

theorem eq_poly540 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly540 =
    6600*v^2 + 4401*v + 1292*v^3 + 3093 := by
  norm_num [poly540, ev3] <;> ring

theorem eq_poly541 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly541 =
    421800*v^2 + (-40977)*v + 133076*v^3 + 66299 := by
  norm_num [poly541, ev3] <;> ring

theorem eq_poly542 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly542 =
    31800*v^2 + 471123*v + 262276*v^3 + (-102401) := by
  norm_num [poly542, ev3] <;> ring

theorem eq_poly543 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly543 =
    416600*v^2 + (-55499)*v + 130492*v^3 + 62393 := by
  norm_num [poly543, ev3] <;> ring

theorem eq_poly54 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly54 =
    (-792000)*a^2*v^2 + 566280*a^2*v + 402000*a*v^2 + (-54180)*a*v + 6600*v^2 + 4401*v + 129200*a*v^3 + 1292*v^3 + 800000*a^3*v^2 + (-572000)*a^3*v + 228000*a^3 + (-225720)*a^2 + 57020*a + 3093 := by
  change (ev3 (Int.castAddHom ℝ) v) poly540 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly541 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly542 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly543 * a^3 = _
  rw [eq_poly540, eq_poly541, eq_poly542, eq_poly543]
  ring

theorem eq_poly5 (y a v : ℝ) :
    (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly5 =
    (-192000)*a^2*v^2 + 866280*a^2*v + 98000*a*v^2 + (-206180)*a*v + (-984000)*y*a^2*v^2 + (-784000)*y*a^2*v + 42960*y*a*v^2 + 104960*y*a*v + 3500*v^2 + 2851*v + 528*y*v^2 + 1128*y*v + 300000*a^2*v^3 + (-22800)*a*v^3 + (-200000)*y^3*a^2*v^2 + (-200000)*y^3*a^2*v + (-552000)*y^3*a*v^2 + (-552000)*y^3*a*v + 784000*y^2*a^2*v^2 + 884000*y^2*a^2*v + 385040*y^2*a*v^2 + 171040*y^2*a*v + (-258)*v^3 + (-200000)*y^4*a^2*v^2 + (-200000)*y^4*a^2*v + 428000*y^4*a*v^2 + 428000*y^4*a*v + (-5500)*y^3*v^2 + (-5500)*y^3*v + (-100000)*y^2*a^2*v^3 + 214000*y^2*a*v^3 + 3772*y^2*v^2 + 1622*y^2*v + (-200000)*y*a^2*v^3 + (-62000)*y*a*v^3 + 800000*a^3*v^2 + (-572000)*a^3*v + 228000*a^3 + (-225720)*a^2 + 57020*a + 4300*y^4*v^2 + 4300*y^4*v + 2150*y^2*v^3 + (-600)*y*v^3 + 3093 := by
  change (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly50 * (1-y)^4 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly51 * y^1 * (1-y)^3 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly52 * y^2 * (1-y)^2 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly53 * y^3 * (1-y)^1 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly54 * y^4 = _
  rw [eq_poly50, eq_poly51, eq_poly52, eq_poly53, eq_poly54]
  ring

theorem eq_poly (x y a v : ℝ) :
    (ev5 (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) x) poly =
    10000 * G5 x y (2*a-1) ((1-v)/2) := by
  change (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly0 * (1-x)^5 +
      (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly1 * x^1 * (1-x)^4 +
      (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly2 * x^2 * (1-x)^3 +
      (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly3 * x^3 * (1-x)^2 +
      (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly4 * x^4 * (1-x)^1 +
      (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly5 * x^5 = _
  rw [eq_poly0, eq_poly1, eq_poly2, eq_poly3, eq_poly4, eq_poly5]
  unfold G5 Q V mu weight target
  ring

theorem sign : G5pos := by
  intro x y u t hx hx' hy hy' hu hu' ht ht'
  have h := correct _ _ certified x y ((1+u)/2) (1-2*t) hx hx' hy hy'
    (by linarith) (by linarith) (by linarith) (by linarith)
  unfold evaluate at h
  rw [eq_poly, show 2*((1+u)/2)-1 = u by ring,
      show (1-(1-2*t))/2 = t by ring] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num : (0 : ℝ) < 10000)

end FormalCuts.Four
end

section -- FormalCuts.Graph
namespace FormalCuts

open Finset
noncomputable section

theorem graph {α β : Type*} (S : Finset α) (T : Finset β)
    (I : α → β → Prop) [∀ a b, Decidable (I a b)] (n : ℝ)
    (he : n = S.card + (T.card : ℝ)) (hn : 100 ≤ n) :
    S.card*T.card*(target - weight*(((T.card : ℝ)-S.card)/n)^2) ≤
      ∑ a ∈ S, ∑ b ∈ T, (if I a b then mu else
        cost n (T.filter (I a)).card (S.filter (fun i => I i b)).card) := by
  let f (a : α) (b : β) : ℝ := if I a b then 1 else 0
  have hb := graph_finset_of_signs Two.sign Four.sign S T f
    (by intros; simp only [f]; split <;> norm_num)
    (by intros; simp only [f]; split <;> norm_num) n he hn
  unfold imbalance at hb
  rw [← he] at hb
  refine le_trans hb (le_of_eq ?_)
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [f, sum_boole]
  split <;> simp only [sub_self, sub_zero, zero_mul,
    one_mul, mul_one, mul_zero, add_zero, zero_add]

end
end FormalCuts
end

section -- FormalCuts.Moments
namespace FormalCuts
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]

def diff (A S : Finset α) : ℝ := (A.card : ℝ) - 2*S.card

theorem flip (A : Finset α) (a : α) (ha : a ∉ A) (f : ℝ → ℝ) :
    ∑ S ∈ (insert a A).powerset, f (diff (insert a A) S) =
      ∑ S ∈ A.powerset, (f (diff A S + 1)+f (diff A S - 1)) := by
  rw [sum_powerset_insert ha, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have h := notMem_of_mem_powerset_of_notMem hS ha
  simp only [diff, card_insert_of_notMem h, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
  congr 2 <;> ring

theorem moment2 (A : Finset α) :
    ∑ S ∈ A.powerset, (diff A S)^2 = A.card * (2 : ℝ)^A.card := by
  induction A using Finset.induction_on with
  | empty => simp [diff]
  | @insert a A ha ih =>
    rw [flip A a ha (fun z => z^2)]
    calc
      _ = ∑ S ∈ A.powerset, (2*(diff A S)^2 + 2) := by
        exact sum_congr rfl fun S _ => by ring
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ih, sum_const, nsmul_eq_mul, card_powerset,
          card_insert_of_notMem ha, pow_succ]
        push_cast
        ring

theorem moment4 (A : Finset α) :
    ∑ S ∈ A.powerset, (diff A S)^4 =
    (3*(A.card : ℝ)^2-2*A.card) * (2:ℝ)^A.card := by
  induction A using Finset.induction_on with
  | empty => simp [diff]
  | @insert a A ha ih =>
    rw [flip A a ha (fun z => z^4)]
    calc
      _ = ∑ S ∈ A.powerset, (2*(diff A S)^4 + 12*(diff A S)^2 + 2) := by
        exact sum_congr rfl fun S _ => by ring
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, ih, moment2, sum_const, nsmul_eq_mul,
          card_powerset, card_insert_of_notMem ha]
        rw [pow_succ (2:ℝ) A.card]
        push_cast
        ring

lemma totals (A : Finset α) (a b : ℝ) :
    ∑ S ∈ A.powerset, S.card*((A\S).card : ℝ)*(a-b*(diff A S)^2) =
       total A*(a-b*(A.card-2 : ℝ)) := by
  calc
    _ = ∑ S ∈ A.powerset, (a*A.card^2/4 -
            ((a+b*A.card^2)/4)*(diff A S)^2 + (b/4)*(diff A S)^4) := by
      refine sum_congr rfl fun S hS => ?_
      have h := mem_powerset.mp hS
      rw [card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]
      unfold diff
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
        moment2, moment4, sum_const, nsmul_eq_mul, card_powerset]
      unfold total
      push_cast
      ring

lemma complement_card (A S : Finset α) (h : S ∈ A.powerset) :
    (↑(A\S).card : ℝ) = A.card - (S.card : ℝ) := by
  have hh := mem_powerset.mp h
  rw [card_sdiff_of_subset hh, Nat.cast_sub (card_le_card hh)]

def cutTarget (A : Finset α) : ℝ :=
  target - weight*((A.card:ℝ)-2)/(A.card:ℝ)^2

theorem sum_cut_target (A : Finset α) :
    ∑ S ∈ A.powerset, S.card*((A\S).card : ℝ)*
        (target - weight*(((↑(A\S).card : ℝ)-S.card)/(A.card:ℝ))^2) =
    total A * cutTarget A := by
  calc
    _ = ∑ S ∈ A.powerset, S.card*((A\S).card : ℝ)*
        (target - (weight/(A.card:ℝ)^2)*(diff A S)^2) := by
      refine sum_congr rfl fun S hS => ?_
      rw [complement_card A S hS]
      unfold diff
      rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [totals]
      unfold cutTarget
      ring

end
end FormalCuts
end

section -- FormalCuts.Aggregate
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α]

lemma sumCuts_add (A : Finset α) (f g : Finset α → α → α → ℝ) :
    sumCuts A (fun S a b => f S a b + g S a b) = sumCuts A f + sumCuts A g := by
  simp only [sumCuts, sum_add_distrib]

lemma sumCuts_mul (A : Finset α) (f : Finset α → α → α → ℝ) (x : ℝ) :
    sumCuts A (fun S a b => x * f S a b) = x * sumCuts A f := by
  simp only [sumCuts, mul_sum]

theorem combined (A : Finset α) (I : Finset α → α → α → Prop)
    (hn : 100 ≤ A.card) :
    total A * cutTarget A ≤ sumCuts A (nonedgeCost A I) + mu * incidences A I := by
  rw [← sum_cut_target, incidences, ← sumCuts_mul, ← sumCuts_add]
  unfold sumCuts
  refine sum_le_sum fun S hS => ?_
  have eqn : (A.card : ℝ) = S.card + (↑(A\S).card : ℝ) := by
    rw [complement_card A S hS]; ring
  refine le_trans (graph S (A\S) (I S) _ eqn (by exact_mod_cast hn)) (le_of_eq ?_)
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  by_cases e : I S b a <;> simp [e, nonedgeCost, leftDeg, rightDeg]

theorem gap_at_100 (n : ℝ) (hn : 100 ≤ n) :
    2*n < (n-1)*(target-weight*(n-2)/n^2 - mu*(67/256)) := by
  have hn' : 0 < n := by linarith
  have h : (n-2)/n^2 ≤ 98/10000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (n-100)]
  have hgap : 200/99 < target-weight*(n-2)/n^2 - mu*(67/256) := by
    unfold target weight mu
    rw [mul_div_assoc]
    linarith
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left hgap (by linarith : 0 < n-1))
  linarith

omit [DecidableEq α] in
theorem excess (A : Finset α) (hn : 100 ≤ A.card) :
    (A.card : ℝ)^2 * 2^A.card / 2 + mu * (67/256 * total A) < total A * cutTarget A := by
  have hr : 100 ≤ (A.card : ℝ) := by exact_mod_cast hn
  have hh : 0 < (A.card : ℝ) * 2^A.card := by
    have hh : 0 < (A.card : ℝ) := by linarith
    positivity
  have h := mul_lt_mul_of_pos_left (gap_at_100 A.card hr) hh
  unfold total cutTarget
  linarith only [h]

theorem many_edges (A : Finset α) (I : Finset α → α → α → Prop)
    (hn : 100 ≤ A.card)
    (hc : sumCuts A (nonedgeCost A I) ≤ (A.card : ℝ)^2 * 2^A.card / 2) :
    67/256 * total A < incidences A I := by
  have hm : 0 < mu := by unfold mu; norm_num
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only [combined A I hn, excess A hn, hc]

end
end FormalCuts
end

end Renneson

theorem solution : type_of% @Renneson.FormalCuts.many_edges := @Renneson.FormalCuts.many_edges
