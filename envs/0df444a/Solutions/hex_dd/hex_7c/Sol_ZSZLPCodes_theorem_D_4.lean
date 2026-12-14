-- Prove2me | solution 1 for ZSZLPCodes.theorem_D_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:44:34.044649+00:00
-- url     : https://prove2.me/submissions/7dcd3227-bedc-49f6-8a5c-072aaf11d030

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_2c.hex_1d.Def_ZSZLPCodes_LPCode
import Definitions.hex_a3.hex_ec.Def_ZSZLPCodes_TannerGraph

open ZSZLPCodes

namespace P2M_dd7c96c7

section
variable {m n : Type*}

/-- Adjacency in the Tanner graph between a column node and a row node. -/
lemma tanner_adj_inl_inr (H : Matrix m n (ZMod 2)) (v : n) (c : m) :
    (tannerGraph H).Adj (Sum.inl v) (Sum.inr c) ↔ H c v = 1 := by
  simp [tannerGraph, tannerRel, SimpleGraph.fromRel_adj]

/-- Adjacency in the Tanner graph between a row node and a column node. -/
lemma tanner_adj_inr_inl (H : Matrix m n (ZMod 2)) (v : n) (c : m) :
    (tannerGraph H).Adj (Sum.inr c) (Sum.inl v) ↔ H c v = 1 := by
  simp [tannerGraph, tannerRel, SimpleGraph.fromRel_adj]

/-- A closed trail `r₁ c₂ r₃ c₄ r₅ c₆ r₇ c₈ r₁` of length `8` in the Tanner graph (rows `rᵢ`,
columns `cⱼ`) forces `girth H ≤ 8`. Only the edges need to be distinct, which holds as soon as the
four columns are distinct and consecutive rows are distinct. -/
lemma girth_le_eight (H : Matrix m n (ZMod 2)) (r1 r3 r5 r7 : m) (c2 c4 c6 c8 : n)
    (e12 : H r1 c2 = 1) (e32 : H r3 c2 = 1) (e34 : H r3 c4 = 1) (e54 : H r5 c4 = 1)
    (e56 : H r5 c6 = 1) (e76 : H r7 c6 = 1) (e78 : H r7 c8 = 1) (e18 : H r1 c8 = 1)
    (h13 : r1 ≠ r3) (h35 : r3 ≠ r5) (h57 : r5 ≠ r7) (h71 : r7 ≠ r1)
    (c24 : c2 ≠ c4) (c26 : c2 ≠ c6) (c28 : c2 ≠ c8) (c46 : c4 ≠ c6) (c48 : c4 ≠ c8)
    (c68 : c6 ≠ c8) :
    girth H ≤ 8 := by
  let w : (tannerGraph H).Walk (Sum.inr r1) (Sum.inr r1) :=
    .cons ((tanner_adj_inr_inl H c2 r1).2 e12) <|
    .cons ((tanner_adj_inl_inr H c2 r3).2 e32) <|
    .cons ((tanner_adj_inr_inl H c4 r3).2 e34) <|
    .cons ((tanner_adj_inl_inr H c4 r5).2 e54) <|
    .cons ((tanner_adj_inr_inl H c6 r5).2 e56) <|
    .cons ((tanner_adj_inl_inr H c6 r7).2 e76) <|
    .cons ((tanner_adj_inr_inl H c8 r7).2 e78) <|
    .cons ((tanner_adj_inl_inr H c8 r1).2 e18) .nil
  have hw : w.IsCircuit := by
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.isTrail_def]
      simp [w, h13, h35, h57, h71, c24, c26, c28, c46, c48, c68, h13.symm, h71.symm]
    · simp [w]
  have h := hw.egirth_le_length
  simpa [w, girth] using h

/-- A `4`-cycle `r₁ c₂ r₃ c₄ r₁` in the Tanner graph. -/
lemma tanner_four_cycle (H : Matrix m n (ZMod 2)) (r1 r3 : m) (c2 c4 : n)
    (e12 : H r1 c2 = 1) (e32 : H r3 c2 = 1) (e34 : H r3 c4 = 1) (e14 : H r1 c4 = 1)
    (h13 : r1 ≠ r3) (c24 : c2 ≠ c4) :
    ∃ (u : n ⊕ m) (p : (tannerGraph H).Walk u u), p.IsCycle ∧ p.length = 4 := by
  refine ⟨Sum.inr r1,
    .cons ((tanner_adj_inr_inl H c2 r1).2 e12) <|
    .cons ((tanner_adj_inl_inr H c2 r3).2 e32) <|
    .cons ((tanner_adj_inr_inl H c4 r3).2 e34) <|
    .cons ((tanner_adj_inl_inr H c4 r1).2 e14) .nil, ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
    simp [h13, c24, h13.symm]
  · simp

/-- The Tanner graph is bipartite, so every cycle has even length `≥ 3`, hence `≥ 4`. -/
lemma four_le_girth (H : Matrix m n (ZMod 2)) : 4 ≤ girth H := by
  let col : (tannerGraph H).Coloring Bool :=
    SimpleGraph.Coloring.mk (fun x => x.isLeft) (by
      intro x y hxy
      rcases x with x | x <;> rcases y with y | y <;>
        simp_all [tannerGraph, tannerRel, SimpleGraph.fromRel_adj])
  rw [girth, SimpleGraph.le_egirth]
  intro u w hw
  have h3 := hw.three_le_length
  have he : Even w.length := (col.even_length_iff_congr w).2 Iff.rfl
  obtain ⟨k, hk⟩ := he
  have : 4 ≤ w.length := by omega
  exact_mod_cast this

end

section
variable {G : Type*} [Group G]

lemma lpHX_00 (a b c d : GA G) (g h : G) : lpHX a b c d (0, g) (0, h) = a.coeff (g * h⁻¹) := rfl
lemma lpHX_04 (a b c d : GA G) (g h : G) : lpHX a b c d (0, g) (4, h) = c.coeff (g⁻¹ * h) := rfl
lemma lpHZ_00 (a b c d : GA G) (g h : G) : lpHZ a b c d (0, g) (0, h) = c.coeff (h⁻¹ * g) := rfl
lemma lpHZ_04 (a b c d : GA G) (g h : G) : lpHZ a b c d (0, g) (4, h) = a.coeff (h * g⁻¹) := rfl

/-- A trinomial has two distinct group elements in its support. -/
lemma two_of_trinomial {a : GA G} (ha : IsTrinomial a) :
    ∃ x y : G, x ≠ y ∧ a.coeff x = 1 ∧ a.coeff y = 1 := by
  classical
  unfold IsTrinomial wt at ha
  obtain ⟨x, y, z, hxy, hxz, hyz, hs⟩ := Finset.card_eq_three.mp ha
  have hx : x ∈ a.coeff.support := by rw [hs]; simp
  have hy : y ∈ a.coeff.support := by rw [hs]; simp
  rw [Finsupp.mem_support_iff] at hx hy
  have key : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  exact ⟨x, y, hxy, key _ hx, key _ hy⟩

/-- `x ≠ y` as soon as `x⁻¹ * y ≠ 1`. -/
lemma ne_of_inv_mul {x y : G} (h : x⁻¹ * y ≠ 1) : x ≠ y := fun e => h (by rw [e, inv_mul_cancel])

/-- `x ≠ y` as soon as `x * y⁻¹ ≠ 1`. -/
lemma ne_of_mul_inv {x y : G} (h : x * y⁻¹ ≠ 1) : x ≠ y := fun e => h (by rw [e, mul_inv_cancel])

end

end P2M_dd7c96c7

open P2M_dd7c96c7 in
theorem solution {G : Type*} [Group G] [Fintype G] (a b c d : GA G)
    (ha : IsTrinomial a) (hb : IsTrinomial b) (hc : IsTrinomial c) (hd : IsTrinomial d) :
    girth (lpHX a b c d) ≤ 8 ∧ girth (lpHZ a b c d) ≤ 8 := by
  obtain ⟨α₁, α₂, hα, ha1, ha2⟩ := two_of_trinomial ha
  obtain ⟨γ₁, γ₂, hγ, hc1, hc2⟩ := two_of_trinomial hc
  have hα' : α₂ * α₁⁻¹ ≠ 1 := fun h => hα (mul_inv_eq_one.mp h).symm
  have hγ' : γ₁ * γ₂⁻¹ ≠ 1 := fun h => hγ (mul_inv_eq_one.mp h)
  have hγ'' : γ₁⁻¹ * γ₂ ≠ 1 := fun h => hγ (inv_mul_eq_one.mp h)
  have hα'' : α₁⁻¹ * α₂ ≠ 1 := fun h => hα (inv_mul_eq_one.mp h)
  have hα3 : α₂⁻¹ * α₁ ≠ 1 := fun h => hα (inv_mul_eq_one.mp h).symm
  constructor
  · -- `H_X`: left moves by `a` on block `Q1`, right moves by `c` on block `Q5`
    apply girth_le_eight (lpHX a b c d)
      (0, 1) (0, α₂ * α₁⁻¹) (0, α₂ * α₁⁻¹ * γ₁ * γ₂⁻¹) (0, γ₁ * γ₂⁻¹)
      (0, α₁⁻¹) (4, α₂ * α₁⁻¹ * γ₁) (0, α₁⁻¹ * γ₁ * γ₂⁻¹) (4, γ₁)
    · rw [lpHX_00]; convert ha1 using 2; group
    · rw [lpHX_00]; convert ha2 using 2; group
    · rw [lpHX_04]; convert hc1 using 2; group
    · rw [lpHX_04]; convert hc2 using 2; group
    · rw [lpHX_00]; convert ha2 using 2; group
    · rw [lpHX_00]; convert ha1 using 2; group
    · rw [lpHX_04]; convert hc2 using 2; group
    · rw [lpHX_04]; convert hc1 using 2; group
    · simp only [ne_eq, Prod.mk.injEq, true_and]
      refine ne_of_inv_mul ?_
      convert hα' using 1; group
    · simp only [ne_eq, Prod.mk.injEq, true_and]
      refine ne_of_inv_mul ?_
      convert hγ' using 1; group
    · simp only [ne_eq, Prod.mk.injEq, true_and]
      refine ne_of_mul_inv ?_
      convert hα' using 1; group
    · simp only [ne_eq, Prod.mk.injEq, true_and]
      refine ne_of_mul_inv ?_
      convert hγ' using 1; group
    · simp
    · simp only [ne_eq, Prod.mk.injEq, true_and]
      refine ne_of_inv_mul ?_
      convert hγ' using 1; group
    · simp
    · simp
    · simp only [ne_eq, Prod.mk.injEq, true_and]
      refine ne_of_mul_inv ?_
      convert hα' using 1; group
    · simp
  · -- `H_Z`: right moves by `c` on block `Q1`, left moves by `a` on block `Q5`
    apply girth_le_eight (lpHZ a b c d)
      (0, 1) (0, γ₁⁻¹ * γ₂) (0, α₂⁻¹ * α₁ * γ₁⁻¹ * γ₂) (0, α₂⁻¹ * α₁)
      (0, γ₁⁻¹) (4, α₁ * γ₁⁻¹ * γ₂) (0, α₂⁻¹ * α₁ * γ₁⁻¹) (4, α₁)
    · rw [lpHZ_00]; convert hc1 using 2; group
    · rw [lpHZ_00]; convert hc2 using 2; group
    · rw [lpHZ_04]; convert ha1 using 2; group
    · rw [lpHZ_04]; convert ha2 using 2; group
    · rw [lpHZ_00]; convert hc2 using 2; group
    · rw [lpHZ_00]; convert hc1 using 2; group
    · rw [lpHZ_04]; convert ha2 using 2; group
    · rw [lpHZ_04]; convert ha1 using 2; group
    · simp only [ne_eq, Prod.mk.injEq, true_and]
      refine ne_of_inv_mul ?_
      convert hγ'' using 1; group
    · simp only [ne_eq, Prod.mk.injEq, true_and]
      refine ne_of_mul_inv ?_
      convert hα'' using 1; group
    · simp only [ne_eq, Prod.mk.injEq, true_and]
      refine (ne_of_inv_mul ?_).symm
      convert hγ'' using 1; group
    · simp only [ne_eq, Prod.mk.injEq, true_and]
      refine ne_of_mul_inv ?_
      convert hα3 using 1; group
    · simp
    · simp only [ne_eq, Prod.mk.injEq, true_and]
      refine ne_of_mul_inv ?_
      convert hα'' using 1; group
    · simp
    · simp
    · simp only [ne_eq, Prod.mk.injEq, true_and]
      refine (ne_of_inv_mul ?_).symm
      convert hγ'' using 1; group
    · simp
