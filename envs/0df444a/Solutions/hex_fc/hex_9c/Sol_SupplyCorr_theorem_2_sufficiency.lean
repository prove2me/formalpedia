-- Prove2me | solution 1 for SupplyCorr.theorem_2_sufficiency
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:58:16.225924+00:00
-- url     : https://prove2.me/submissions/491f4b5b-5aa8-451d-b534-9b9426ffe587

import Mathlib
import Definitions.hex_0a.hex_da.Def_SupplyCorr_Model

open Matrix

open SupplyCorr

namespace SupplyCorrSufficiency

/-- If `t * b ≤ a` for every `t > 0`, then `0 ≤ a` (let `t → 0⁺`). -/
private theorem nonneg_of_forall_pos_mul_le {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → t * b ≤ a) : 0 ≤ a := by
  by_contra ha
  have ha' : a < 0 := lt_of_not_ge ha
  rcases le_or_gt 0 b with hb | hb
  · -- `b ≥ 0`: take `t = 1`
    have h1 := h 1 one_pos
    linarith
  · -- `b < 0`: take `t = a / (2 b) > 0`, for which `t * b = a / 2 > a`
    have hb2 : 2 * b < 0 := by linarith
    have ht : 0 < a / (2 * b) := div_pos_of_neg_of_neg ha' hb2
    have h1 := h _ ht
    have hbne : b ≠ 0 := ne_of_lt hb
    have e : a / (2 * b) * b = a / 2 := by
      field_simp
    rw [e] at h1
    linarith

/-- A plan supplied at prices `p` earns at `p` at least as much as any plan in the image of `y`:
monotonicity is applied to `(z, p)` and `(z', t • p')` for all `t > 0`, and `t → 0⁺`. -/
private theorem dot_le_of_mem_image {N : ℕ} (y : (Fin N → ℝ) → Set (Fin N → ℝ))
    (hmono : IsMonotoneSet (graph y)) (hhom : IsHomogeneousZero y)
    {p z z' : Fin N → ℝ} (hz : z ∈ y p) (hz' : z' ∈ image y) :
    p ⬝ᵥ z' ≤ p ⬝ᵥ z := by
  obtain ⟨p', hp'⟩ := hz'
  have key : ∀ t : ℝ, 0 < t → t * ((z - z') ⬝ᵥ p') ≤ (z - z') ⬝ᵥ p := by
    intro t ht
    have h1 : z' ∈ y (t • p') := by
      rw [hhom p' t ht]
      exact hp'
    have h2 : 0 ≤ (z - z') ⬝ᵥ (p - t • p') := hmono (z, p) hz (z', t • p') h1
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at h2
    linarith
  have h3 : 0 ≤ (z - z') ⬝ᵥ p := nonneg_of_forall_pos_mul_le key
  rw [sub_dotProduct, dotProduct_comm z p, dotProduct_comm z' p] at h3
  linarith

/-- An upper bound for a linear functional on a set persists on the closure of its convex hull,
because a closed half-space is convex and closed. -/
private theorem dot_le_on_closure_convexHull {N : ℕ} (S : Set (Fin N → ℝ)) (p : Fin N → ℝ)
    (c : ℝ) (h : ∀ w ∈ S, p ⬝ᵥ w ≤ c) :
    ∀ w ∈ closure (convexHull ℝ S), p ⬝ᵥ w ≤ c := by
  have hconv : Convex ℝ {w : Fin N → ℝ | p ⬝ᵥ w ≤ c} := by
    intro a ha b hb s t hs ht hst
    have ha' : p ⬝ᵥ a ≤ c := ha
    have hb' : p ⬝ᵥ b ≤ c := hb
    show p ⬝ᵥ (s • a + t • b) ≤ c
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h1 : s * (p ⬝ᵥ a) ≤ s * c := mul_le_mul_of_nonneg_left ha' hs
    have h2 : t * (p ⬝ᵥ b) ≤ t * c := mul_le_mul_of_nonneg_left hb' ht
    have h3 : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
    linarith
  have hclosed : IsClosed {w : Fin N → ℝ | p ⬝ᵥ w ≤ c} :=
    isClosed_le (continuous_const.dotProduct continuous_id) continuous_const
  have hsub : S ⊆ {w : Fin N → ℝ | p ⬝ᵥ w ≤ c} := h
  intro w hw
  exact closure_minimal (convexHull_min hsub hconv) hclosed hw

end SupplyCorrSufficiency

theorem solution {N : ℕ} (y : (Fin N → ℝ) → Set (Fin N → ℝ))
    (hmax : IsMaximalMonotone y) (hhom : IsHomogeneousZero y) :
    (closure (convexHull ℝ (image y))).Nonempty ∧
      ∀ p, y p = optSet (closure (convexHull ℝ (image y))) p := by
  obtain ⟨hmono, hmaxl⟩ := hmax
  -- `Im(y) ⊆ Y`
  have himg : image y ⊆ closure (convexHull ℝ (image y)) :=
    (subset_convexHull ℝ (image y)).trans subset_closure
  -- every supplied plan is optimal over `Y`
  have hsub : ∀ (p z : Fin N → ℝ), z ∈ y p →
      z ∈ optSet (closure (convexHull ℝ (image y))) p := by
    intro p z hz
    refine ⟨himg ⟨p, hz⟩, ?_⟩
    exact SupplyCorrSufficiency.dot_le_on_closure_convexHull (image y) p (p ⬝ᵥ z)
      (fun w hw => SupplyCorrSufficiency.dot_le_of_mem_image y hmono hhom hz hw)
  refine ⟨?_, ?_⟩
  · -- a maximal monotone graph is nonempty, hence so is `Y`
    by_cases hG : (graph y).Nonempty
    · obtain ⟨⟨z, p⟩, hzp⟩ := hG
      exact ⟨z, himg ⟨p, hzp⟩⟩
    · exfalso
      have hGe : graph y = ∅ := Set.not_nonempty_iff_eq_empty.mp hG
      have hsing : IsMonotoneSet ({((0 : Fin N → ℝ), (0 : Fin N → ℝ))} :
          Set ((Fin N → ℝ) × (Fin N → ℝ))) := by
        intro a ha b hb
        rw [Set.mem_singleton_iff] at ha hb
        rw [ha, hb, sub_self, zero_dotProduct]
      have heq := hmaxl _ hsing (by rw [hGe]; exact Set.empty_subset _)
      rw [hGe] at heq
      exact Set.singleton_ne_empty _ heq
  · intro p
    ext z
    constructor
    · exact hsub p z
    · rintro ⟨hzY, hzopt⟩
      -- `(z, p)` is monotonically related to every point of the graph
      have hkey : ∀ b ∈ graph y, 0 ≤ (z - b.1) ⬝ᵥ (p - b.2) := by
        rintro ⟨z', p'⟩ hb
        have h1 : p ⬝ᵥ z' ≤ p ⬝ᵥ z := hzopt z' (himg ⟨p', hb⟩)
        have h2 : p' ⬝ᵥ z ≤ p' ⬝ᵥ z' := (hsub p' z' hb).2 z hzY
        show 0 ≤ (z - z') ⬝ᵥ (p - p')
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm z p,
          dotProduct_comm z' p, dotProduct_comm z p', dotProduct_comm z' p']
        linarith
      -- hence the graph with `(z, p)` added is still monotone
      have hG' : IsMonotoneSet (insert (z, p) (graph y)) := by
        intro a ha b hb
        rcases Set.mem_insert_iff.mp ha with rfl | ha
        · rcases Set.mem_insert_iff.mp hb with rfl | hb
          · rw [sub_self, zero_dotProduct]
          · exact hkey b hb
        · rcases Set.mem_insert_iff.mp hb with rfl | hb
          · have h1 : 0 ≤ (z - a.1) ⬝ᵥ (p - a.2) := hkey a ha
            have e : (a.1 - z) ⬝ᵥ (a.2 - p) = (z - a.1) ⬝ᵥ (p - a.2) := by
              rw [← neg_sub z a.1, ← neg_sub p a.2, neg_dotProduct_neg]
            rw [e]
            exact h1
          · exact hmono a ha b hb
      -- maximality forces `(z, p)` to lie in the graph already
      have heq := hmaxl _ hG' (Set.subset_insert _ _)
      have hmem : (z, p) ∈ graph y := by
        rw [← heq]
        exact Set.mem_insert _ _
      exact hmem
