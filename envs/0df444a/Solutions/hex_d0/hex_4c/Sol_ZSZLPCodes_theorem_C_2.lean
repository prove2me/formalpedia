-- Prove2me | solution 1 for ZSZLPCodes.theorem_C_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:32:08.805321+00:00
-- url     : https://prove2.me/submissions/5fcc8668-22a8-45eb-ae0b-269b2713be26

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_58.hex_73.Def_ZSZLPCodes_TwoBlock

open Matrix

open ZSZLPCodes

namespace P2M_d04cd685

open scoped commutatorElement

open Classical in
/-- `σ = Σ_{k ∈ [G,G]} k ∈ F₂[G]` (local copy). -/
noncomputable def sig (G : Type*) [Group G] [Fintype G] : GA G :=
  ∑ k ∈ Finset.univ.filter (fun g : G => g ∈ commutator G), MonoidAlgebra.of (ZMod 2) G k

/-- In `F₂[G]`, every element is its own additive inverse. -/
lemma add_self {G : Type*} [Group G] (x : GA G) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_smul]

variable {G : Type*} [Group G] [Fintype G]

/-- `c σ = σ` for `c ∈ [G, G]`. -/
lemma of_mul_sig {c : G} (hc : c ∈ commutator G) :
    MonoidAlgebra.of (ZMod 2) G c * sig G = sig G := by
  unfold sig
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun k => c * k) (fun k => c⁻¹ * k) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact Subgroup.mul_mem _ hc ha
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hc) ha
  · intro a _
    simp
  · intro a _
    simp
  · intro a _
    exact (map_mul (MonoidAlgebra.of (ZMod 2) G) c a).symm

/-- `g h σ = h g σ` for `g, h ∈ G`. -/
lemma mul_comm_sig_of (g h : G) :
    MonoidAlgebra.of (ZMod 2) G g * MonoidAlgebra.of (ZMod 2) G h * sig G =
      MonoidAlgebra.of (ZMod 2) G h * MonoidAlgebra.of (ZMod 2) G g * sig G := by
  have hc : (g * h)⁻¹ * (h * g) ∈ commutator G := by
    have : (g * h)⁻¹ * (h * g) = ⁅h⁻¹, g⁻¹⁆ := by
      rw [commutatorElement_def]
      group
    rw [this, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have key : MonoidAlgebra.of (ZMod 2) G h * MonoidAlgebra.of (ZMod 2) G g =
      MonoidAlgebra.of (ZMod 2) G g * MonoidAlgebra.of (ZMod 2) G h *
        MonoidAlgebra.of (ZMod 2) G ((g * h)⁻¹ * (h * g)) := by
    rw [← map_mul, ← map_mul, ← map_mul]
    congr 1
    group
  rw [key, mul_assoc (MonoidAlgebra.of (ZMod 2) G g * MonoidAlgebra.of (ZMod 2) G h),
    of_mul_sig hc]

/-- `a b σ = b a σ` for all `a, b ∈ F₂[G]`. -/
lemma mul_comm_sig (a b : GA G) : a * b * sig G = b * a * sig G := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of h => exact mul_comm_sig_of g h
    | add x y hx hy => simp only [mul_add, add_mul, hx, hy]
    | smul r x hx => simp only [mul_smul_comm, smul_mul_assoc, hx]
  | add x y hx hy => simp only [add_mul, mul_add, hx, hy]
  | smul r x hx => simp only [smul_mul_assoc, mul_smul_comm, hx]

/-- Coefficient of a product as a convolution sum. -/
lemma coeff_mul_eq_sum (x y : GA G) (g : G) :
    (x * y).coeff g = ∑ h, x.coeff (g * h⁻¹) * y.coeff h := by
  rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype]
  intro h
  simp

/-- `wt (x y) ≤ wt x · wt y`. -/
lemma wt_mul_le (x y : GA G) : wt (x * y) ≤ wt x * wt y := by
  classical
  unfold wt
  exact (Finset.card_le_card (MonoidAlgebra.support_coeff_mul_subset x y)).trans
    Finset.card_mul_le

/-- `wt (Σ_{k ∈ S} k) ≤ |S|`. -/
lemma wt_sum_of_le (S : Finset G) : wt (∑ k ∈ S, MonoidAlgebra.of (ZMod 2) G k) ≤ S.card := by
  classical
  unfold wt
  apply Finset.card_le_card
  intro x hx
  rw [MonoidAlgebra.coeff_sum, Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hx
  by_contra hxS
  apply hx
  apply Finset.sum_eq_zero
  intro k hk
  have : k ≠ x := fun h => hxS (h ▸ hk)
  simp [this]

/-- `wt σ ≤ |[G,G]|`. -/
lemma wt_sig_le : wt (sig G) ≤ Nat.card (commutator G) := by
  classical
  unfold sig
  refine (wt_sum_of_le _).trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ (fun x => by simp)).symm

/-- `σ ≠ 0` (its coefficient at `1` is `1`). -/
lemma sig_ne_zero : sig G ≠ 0 := by
  classical
  intro h
  have h1 : (sig G).coeff 1 = 1 := by
    unfold sig
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single (1 : G)]
    · simp
    · intro k _ hk
      simp [hk]
    · intro h1
      exfalso
      apply h1
      simp
  rw [h] at h1
  simp at h1

/-- Hamming weight of a two-block vector. -/
lemma hamming_two (u w : GA G) :
    hammingNorm (fun p : Fin 2 × G => (![u, w] p.1).coeff p.2) = wt u + wt w := by
  classical
  have hsupp : ∀ p : GA G, wt p = ∑ y, if p.coeff y ≠ 0 then 1 else 0 := by
    intro p
    unfold wt
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp
  unfold hammingNorm
  rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_two, hsupp u, hsupp w]
  rfl

/-- `H_left (u, w) = a u + b w`. -/
lemma Hleft_mulVec (a b u w : GA G) :
    Hleft a b *ᵥ (fun p : Fin 2 × G => (![u, w] p.1).coeff p.2) =
      fun g => (a * u + b * w).coeff g := by
  funext g
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h0 : ∀ y, Hleft a b g (0, y) = a.coeff (g * y⁻¹) := fun y => rfl
  have h1 : ∀ y, Hleft a b g (1, y) = b.coeff (g * y⁻¹) := fun y => rfl
  simp only [h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_eq_sum, coeff_mul_eq_sum]

lemma codeDistance_le {m n : Type*} [Fintype n] (H : Matrix m n (ZMod 2)) (v : n → ZMod 2)
    (hv : H *ᵥ v = 0) (hne : v ≠ 0) : codeDistance H ≤ (hammingNorm v : ℕ∞) := by
  unfold codeDistance
  exact iInf_le_of_le v (iInf_le_of_le hv (iInf_le_of_le hne le_rfl))

end P2M_d04cd685

theorem solution {G : Type*} [Group G] [Fintype G] (a b : GA G)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    codeDistance (Hleft a b) ≤ (((wt a + wt b) * Nat.card (commutator G) : ℕ) : ℕ∞) := by
  classical
  have key : ∀ u w : GA G, a * u + b * w = 0 → (u ≠ 0 ∨ w ≠ 0) →
      codeDistance (Hleft a b) ≤ ((wt u + wt w : ℕ) : ℕ∞) := by
    intro u w huw hne
    rw [← P2M_d04cd685.hamming_two u w]
    apply P2M_d04cd685.codeDistance_le
    · rw [P2M_d04cd685.Hleft_mulVec, huw]
      funext g
      simp
    · intro h0
      rcases hne with hu | hw
      · apply hu
        ext y
        have := congrFun h0 (0, y)
        simpa using this
      · apply hw
        ext y
        have := congrFun h0 (1, y)
        simpa using this
  have hwa : 1 ≤ wt a := by
    unfold wt
    rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finsupp.support_eq_empty,
      MonoidAlgebra.coeff_eq_zero]
    exact ha
  set K := Nat.card (commutator G) with hK
  by_cases h : a * P2M_d04cd685.sig G = 0
  · refine (key (P2M_d04cd685.sig G) 0 (by rw [h, mul_zero, add_zero])
      (Or.inl P2M_d04cd685.sig_ne_zero)).trans ?_
    have h1 := P2M_d04cd685.wt_sig_le (G := G)
    have h2 : wt (0 : GA G) = 0 := by unfold wt; simp
    have : wt (P2M_d04cd685.sig G) + wt (0 : GA G) ≤ (wt a + wt b) * K := by
      rw [h2, add_zero]
      calc wt (P2M_d04cd685.sig G) ≤ K := h1
        _ = 1 * K := (one_mul K).symm
        _ ≤ (wt a + wt b) * K := Nat.mul_le_mul_right K (by omega)
    exact_mod_cast this
  · refine (key (b * P2M_d04cd685.sig G) (a * P2M_d04cd685.sig G) ?_ (Or.inr h)).trans ?_
    · rw [← mul_assoc, ← mul_assoc, P2M_d04cd685.mul_comm_sig a b, P2M_d04cd685.add_self]
    · have h1 := P2M_d04cd685.wt_mul_le b (P2M_d04cd685.sig G)
      have h2 := P2M_d04cd685.wt_mul_le a (P2M_d04cd685.sig G)
      have h3 := P2M_d04cd685.wt_sig_le (G := G)
      have : wt (b * P2M_d04cd685.sig G) + wt (a * P2M_d04cd685.sig G) ≤ (wt a + wt b) * K := by
        calc wt (b * P2M_d04cd685.sig G) + wt (a * P2M_d04cd685.sig G)
            ≤ wt b * wt (P2M_d04cd685.sig G) + wt a * wt (P2M_d04cd685.sig G) :=
              Nat.add_le_add h1 h2
          _ ≤ wt b * K + wt a * K :=
              Nat.add_le_add (Nat.mul_le_mul_left _ h3) (Nat.mul_le_mul_left _ h3)
          _ = (wt a + wt b) * K := by ring
      exact_mod_cast this
