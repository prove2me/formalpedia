-- Prove2me | solution 1 for MildHamilton.Main.bip_cutdense_of_norm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:11:17.434267+00:00
-- url     : https://prove2.me/submissions/ede1c08f-5799-4c1b-bc26-01da45b79b60

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
import Definitions.hex_8b.hex_99.Def_MildHamilton_Main_Assembly

open scoped Matrix.Norms.L2Operator
open Matrix MildHamilton.Main

namespace MHx_GL

lemma bilin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (F : Matrix m n ℝ) (x : m → ℝ) (y : n → ℝ) :
    |∑ i, ∑ j, x i * F i j * y j| ≤ ‖F‖ * ((∑ i, x i ^ 2) + ∑ j, y j ^ 2) / 2 := by
  have h1 : ∑ i, ∑ j, x i * F i j * y j = x ⬝ᵥ (F *ᵥ y) := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  have hop := Matrix.l2_opNorm_mulVec F (WithLp.toLp 2 y)
  have hcs := abs_real_inner_le_norm (WithLp.toLp 2 x : EuclideanSpace ℝ m)
    ((EuclideanSpace.equiv m ℝ).symm (F *ᵥ y))
  have hin : inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ m)
      ((EuclideanSpace.equiv m ℝ).symm (F *ᵥ y)) = x ⬝ᵥ (F *ᵥ y) := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have nx : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 = ∑ i, x i ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp
  have ny : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ n)‖ ^ 2 = ∑ i, y i ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp
  rw [h1, ← hin, ← nx, ← ny]
  set a := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ m)‖
  set b := ‖(WithLp.toLp 2 y : EuclideanSpace ℝ n)‖
  have hF : 0 ≤ ‖F‖ := norm_nonneg _
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  calc _ ≤ a * ‖(EuclideanSpace.equiv m ℝ).symm (F *ᵥ y)‖ := hcs
    _ ≤ a * (‖F‖ * b) := mul_le_mul_of_nonneg_left hop ha
    _ ≤ ‖F‖ * (a ^ 2 + b ^ 2) / 2 := by
        nlinarith [sq_nonneg (a - b), mul_nonneg hF (sq_nonneg (a-b))]

open Classical in
noncomputable def adj01 {V : Type*} (G : SimpleGraph V) (u v : V) : ℝ := if G.Adj u v then 1 else 0

lemma adj01_symm {V : Type*} (G : SimpleGraph V) (u v : V) : adj01 G u v = adj01 G v u := by
  unfold adj01; by_cases h : G.Adj u v
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

lemma nbrCount_eq_sum {V : Type*} (G : SimpleGraph V) (v : V) (Y : Finset V) :
    (nbrCount G v Y : ℝ) = ∑ y ∈ Y, adj01 G v y := by
  classical
  unfold nbrCount adj01
  rw [Finset.card_filter]; push_cast; rfl

/-- Step A: the quadratic-form inequality. -/
lemma quad_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X Y : Finset V) (hXY : Disjoint X Y) (c δmin β : ℝ)
    (hdegX : ∀ v ∈ X, δmin ≤ (nbrCount G v Y : ℝ)) (hdegY : ∀ v ∈ Y, δmin ≤ (nbrCount G v X : ℝ))
    (hnorm : opNorm (centeredBiadj G c X Y) ≤ β) (z : V → ℝ) :
    (δmin - β) * (∑ v ∈ X ∪ Y, z v ^ 2) - 2 * c * ((∑ x ∈ X, z x) * (∑ y ∈ Y, z y)) ≤
      ∑ x ∈ X, ∑ y ∈ Y, adj01 G x y * (z x - z y) ^ 2 := by
  classical
  -- expansion
  have hexp : ∑ x ∈ X, ∑ y ∈ Y, adj01 G x y * (z x - z y) ^ 2 =
      (∑ x ∈ X, z x ^ 2 * (nbrCount G x Y : ℝ)) + (∑ y ∈ Y, z y ^ 2 * (nbrCount G y X : ℝ))
        - 2 * ∑ x ∈ X, ∑ y ∈ Y, z x * adj01 G x y * z y := by
    simp only [nbrCount_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm (s := Y) (t := X) (f := fun y x => z y ^ 2 * adj01 G y x)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro y _
    rw [adj01_symm G y x]; ring
  have hX : δmin * ∑ x ∈ X, z x ^ 2 ≤ ∑ x ∈ X, z x ^ 2 * (nbrCount G x Y : ℝ) := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro x hx
    nlinarith [hdegX x hx, sq_nonneg (z x)]
  have hY : δmin * ∑ y ∈ Y, z y ^ 2 ≤ ∑ y ∈ Y, z y ^ 2 * (nbrCount G y X : ℝ) := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro y hy
    nlinarith [hdegY y hy, sq_nonneg (z y)]
  -- bilinear term
  have hce : ∀ (u : X) (w : Y), centeredBiadj G c X Y u w = adj01 G u w - c := by
    intro u w; rfl
  have hT : ∑ u : X, ∑ w : Y, z u * centeredBiadj G c X Y u w * z w =
      ∑ x ∈ X, ∑ y ∈ Y, z x * (adj01 G x y - c) * z y := by
    calc ∑ u : X, ∑ w : Y, z u * centeredBiadj G c X Y u w * z w
        = ∑ u : X, ∑ w : Y, z u * (adj01 G u w - c) * z w := by
          apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro w _; rw [hce]
      _ = ∑ x ∈ X, ∑ y ∈ Y, z x * (adj01 G x y - c) * z y :=
          (Finset.sum_coe_sort X (fun x => ∑ w : Y, z x * (adj01 G x w - c) * z w)).trans
            (Finset.sum_congr rfl fun x _ =>
              Finset.sum_coe_sort Y (fun y => z x * (adj01 G x y - c) * z y))
  have hbil : ∑ x ∈ X, ∑ y ∈ Y, z x * adj01 G x y * z y =
      (∑ u : X, ∑ w : Y, z u * centeredBiadj G c X Y u w * z w) +
        c * ((∑ x ∈ X, z x) * (∑ y ∈ Y, z y)) := by
    rw [hT, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _
    ring
  have hB := bilin_le (centeredBiadj G c X Y) (fun u : X => z u) (fun w : Y => z w)
  have hsX : ∑ i : X, (fun u : X => z u) i ^ 2 = ∑ x ∈ X, z x ^ 2 := Finset.sum_coe_sort X (fun x => z x ^ 2)
  have hsY : ∑ i : Y, (fun u : Y => z u) i ^ 2 = ∑ x ∈ Y, z x ^ 2 := Finset.sum_coe_sort Y (fun x => z x ^ 2)
  rw [hsX, hsY] at hB
  have hn : ‖centeredBiadj G c X Y‖ ≤ β := hnorm
  have hpos : 0 ≤ ∑ x ∈ X, z x ^ 2 + ∑ y ∈ Y, z y ^ 2 := by positivity
  have hB2 : ∑ u : X, ∑ w : Y, z u * centeredBiadj G c X Y u w * z w ≤
      β * (∑ x ∈ X, z x ^ 2 + ∑ y ∈ Y, z y ^ 2) / 2 := by
    have := le_abs_self (∑ u : X, ∑ w : Y, z u * centeredBiadj G c X Y u w * z w)
    have h3 : ‖centeredBiadj G c X Y‖ * (∑ x ∈ X, z x ^ 2 + ∑ y ∈ Y, z y ^ 2) ≤
        β * (∑ x ∈ X, z x ^ 2 + ∑ y ∈ Y, z y ^ 2) := mul_le_mul_of_nonneg_right hn hpos
    linarith
  rw [Finset.sum_union hXY, hexp, hbil]
  nlinarith [hB2, hX, hY]

open Classical in
noncomputable def ind {V : Type*} (S : Finset V) (v : V) : ℝ := if v ∈ S then 1 else 0

open Classical in
noncomputable def Fe {V : Type*} (G : SimpleGraph V) (X Y S : Finset V) (u v : V) : ℝ :=
  if u ∈ S ∧ v ∉ S ∧ (bipGraph G X Y).Adj u v then 1 else 0

lemma Fe_same {V : Type*} (G : SimpleGraph V) (X Y S : Finset V) (hXY : Disjoint X Y)
    (u v : V) (huv : (u ∈ X ∧ v ∈ X) ∨ (u ∈ Y ∧ v ∈ Y)) :
    Fe G X Y S u v = 0 := by
  unfold Fe
  rw [if_neg]
  rintro ⟨_, _, _, h⟩
  have d := Finset.disjoint_left.mp hXY
  rcases huv with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h with ⟨c, e⟩ | ⟨c, e⟩
  · exact d b e
  · exact d a c
  · exact d c a
  · exact d e b

lemma Fe_pair {V : Type*} (G : SimpleGraph V) (X Y S : Finset V)
    (x y : V) (hx : x ∈ X) (hy : y ∈ Y) :
    Fe G X Y S x y + Fe G X Y S y x = adj01 G x y * (ind S x - ind S y) ^ 2 := by
  have hbxy : (bipGraph G X Y).Adj x y ↔ G.Adj x y := by
    show (G.Adj x y ∧ ((x ∈ X ∧ y ∈ Y) ∨ (x ∈ Y ∧ y ∈ X))) ↔ G.Adj x y
    exact ⟨fun h => h.1, fun h => ⟨h, Or.inl ⟨hx, hy⟩⟩⟩
  have hbyx : (bipGraph G X Y).Adj y x ↔ G.Adj x y := by
    show (G.Adj y x ∧ ((y ∈ X ∧ x ∈ Y) ∨ (y ∈ Y ∧ x ∈ X))) ↔ G.Adj x y
    exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, Or.inr ⟨hy, hx⟩⟩⟩
  by_cases a : G.Adj x y <;> by_cases b : x ∈ S <;> by_cases c : y ∈ S <;>
    simp [Fe, adj01, ind, hbxy, hbyx, a, b, c]

open Classical in
lemma edge_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X Y : Finset V) (hXY : Disjoint X Y) (S : Finset V) (hS : S ⊆ X ∪ Y) :
    (((S ×ˢ ((X ∪ Y) \ S)).filter (fun e => (bipGraph G X Y).Adj e.1 e.2)).card : ℝ) =
      ∑ x ∈ X, ∑ y ∈ Y, adj01 G x y * (ind S x - ind S y) ^ 2 := by
  have hset : ((S ×ˢ ((X ∪ Y) \ S)).filter (fun e => (bipGraph G X Y).Adj e.1 e.2)) =
      ((X ∪ Y) ×ˢ (X ∪ Y)).filter
        (fun e => e.1 ∈ S ∧ e.2 ∉ S ∧ (bipGraph G X Y).Adj e.1 e.2) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hu, hv, hvS⟩, ha⟩; exact ⟨⟨hS hu, hv⟩, hu, hvS, ha⟩
    · rintro ⟨⟨_, hv⟩, hu, hvS, ha⟩; exact ⟨⟨hu, hv, hvS⟩, ha⟩
  rw [hset, Finset.card_filter, Finset.sum_product]
  push_cast
  have hF : ∀ u v : V, (if (u, v).1 ∈ S ∧ (u, v).2 ∉ S ∧ (bipGraph G X Y).Adj (u, v).1 (u, v).2
      then (1 : ℝ) else 0) = Fe G X Y S u v := fun u v => by
    unfold Fe; split_ifs <;> first | rfl | (exfalso; tauto)
  simp only [hF]
  rw [Finset.sum_union hXY]
  rw [Finset.sum_congr rfl (fun u _ => Finset.sum_union (f := fun v => Fe G X Y S u v) hXY),
    Finset.sum_congr rfl (fun u _ => Finset.sum_union (f := fun v => Fe G X Y S u v) hXY),
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ u ∈ X, ∑ v ∈ X, Fe G X Y S u v = 0 :=
    Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv =>
      Fe_same G X Y S hXY u v (Or.inl ⟨hu, hv⟩)
  have h2 : ∑ u ∈ Y, ∑ v ∈ Y, Fe G X Y S u v = 0 :=
    Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv =>
      Fe_same G X Y S hXY u v (Or.inr ⟨hu, hv⟩)
  rw [h1, h2, Finset.sum_comm (s := Y) (t := X)]
  rw [zero_add, add_zero, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x hx
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y hy
  exact Fe_pair G X Y S x y hx hy

end MHx_GL

open MHx_GL in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) (hXY : Disjoint X Y) (c δmin β : ℝ) (hc : 0 ≤ c)
    (hdegX : ∀ v ∈ X, δmin ≤ (nbrCount G v Y : ℝ)) (hdegY : ∀ v ∈ Y, δmin ≤ (nbrCount G v X : ℝ))
    (hnorm : opNorm (centeredBiadj G c X Y) ≤ β) :
    CutDenseOn (bipGraph G X Y) (X ∪ Y) ((δmin - β) / ((X ∪ Y).card : ℝ)) := by
  classical
  intro S hS
  refine le_trans ?_ (le_of_eq (by convert (edge_eq G X Y hXY S hS).symm))
  set q : ℝ := ((X ∪ Y).card : ℝ) with hq
  set sS : ℝ := (S.card : ℝ) with hsS
  have hsd : (((X ∪ Y) \ S).card : ℝ) = q - sS := by
    rw [Finset.card_sdiff_of_subset hS, Nat.cast_sub (Finset.card_le_card hS)]
  refine le_trans (le_of_eq ?_) (?_ : (δmin - β) / q * sS * (q - sS) ≤ _)
  · congr 1; convert hsd
  rcases eq_or_lt_of_le (Nat.cast_nonneg (X ∪ Y).card : (0:ℝ) ≤ q) with h0 | hpos
  · have hq0 : q = 0 := by rw [hq]; exact h0.symm
    rw [hq0, div_zero, zero_mul, zero_mul]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (by unfold adj01; split_ifs <;> norm_num) (sq_nonneg _)
  set z : V → ℝ := fun v => ind S v - sS / q with hz
  have hdiff : ∀ x y, ind S x - ind S y = z x - z y := fun x y => by simp [hz]
  simp only [hdiff]
  have hQ := quad_bound G X Y hXY c δmin β hdegX hdegY hnorm z
  have hqne : q ≠ 0 := by rw [hq]; exact hpos.ne'
  have hindE : ∀ v, ind S v = if v ∈ S then 1 else 0 := fun v => by
    unfold ind; split_ifs <;> first | rfl | (exfalso; tauto)
  have hind : ∑ v ∈ X ∪ Y, ind S v = sS := by
    simp only [hindE]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS]; simp [hsS]
  have hind2 : ∑ v ∈ X ∪ Y, ind S v ^ 2 = sS := by
    rw [← hind]; apply Finset.sum_congr rfl; intro v _; unfold ind; split_ifs <;> norm_num
  have hsum0 : ∑ v ∈ X ∪ Y, z v = 0 := by
    simp only [hz, Finset.sum_sub_distrib, hind, Finset.sum_const, nsmul_eq_mul]
    rw [← hq]; field_simp; ring
  have hsq : ∑ v ∈ X ∪ Y, z v ^ 2 = sS * (q - sS) / q := by
    have : ∀ v, z v ^ 2 = ind S v ^ 2 - 2 * (sS / q) * ind S v + (sS / q) ^ 2 := fun v => by
      simp only [hz]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hind,
      hind2, Finset.sum_const, nsmul_eq_mul]
    rw [← hq]; field_simp; ring
  rw [Finset.sum_union hXY] at hsum0
  have hYX : ∑ y ∈ Y, z y = -∑ x ∈ X, z x := by linarith
  rw [hYX, hsq] at hQ
  have hcc : 0 ≤ c * (∑ x ∈ X, z x) ^ 2 := mul_nonneg hc (sq_nonneg _)
  have : (δmin - β) / q * sS * (q - sS) = (δmin - β) * (sS * (q - sS) / q) := by
    field_simp
  rw [this]
  nlinarith [hQ, hcc]

