-- Prove2me | solution 1 for InvariantMoneySecurity.Decomposition.Supplement.stabilizer_cosets_path_products
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:22:18.629118+00:00
-- url     : https://prove2.me/submissions/92c851c9-f2c5-4b88-bc06-776827a78567

import Definitions.hex_9a.hex_ae.Def_InvariantMoneySecurity_Decomposition_Supplement_Words
set_option autoImplicit false

open InvariantMoneySecurity.Decomposition
open InvariantMoneySecurity.Decomposition.Supplement
open scoped Pointwise

theorem solution {n : ℕ} (D : FiniteScheme n) (x : D.Object)
    (W : Type) [Group W] [Fintype W] [MulAction W {y // y ∈ D.orbit x}]
    (x₀ : {y // y ∈ D.orbit x}) (hx₀ : x₀.val = x.val)
    (honto : ∀ y : {y // y ∈ D.orbit x}, ∃ w : W, w • x₀ = y) :
    ((∃ S : Subgroup W, ∀ w : W, w ∈ S ↔ w • x₀ = x₀) ∧
      (∀ (y : {y // y ∈ D.orbit x}) (w : W), w • x₀ = y →
        {w' : W | w' • x₀ = y} = w • (MulAction.stabilizer W x₀ : Set W)) ∧
      (∀ y : {y // y ∈ D.orbit x},
        Nat.card {w : W // w • x₀ = y} = Nat.card (MulAction.stabilizer W x₀)) ∧
      Fintype.card W = (D.orbit x).card * Nat.card (MulAction.stabilizer W x₀)) ∧
    ∀ g : Fin D.moveCount → W,
      (∀ s (w : W), ((g s * w) • x₀).val = moveBits D s (w • x₀).val) →
      (∀ (l : List (Fin D.moveCount)) (y : {y // y ∈ D.orbit x}),
          (applyWord D l x).val = y.val → wordProduct g l • x₀ = y) ∧
      (∀ path : {y // y ∈ D.orbit x} → List (Fin D.moveCount),
          (∀ y, (applyWord D (path y) x).val = y.val) →
          ∀ y, wordProduct g (path y) • x₀ = y) := by
  -- (b) fibres of the orbit map are left cosets of the stabilizer
  have hcoset : ∀ (y : {y // y ∈ D.orbit x}) (w : W), w • x₀ = y →
      {w' : W | w' • x₀ = y} = w • (MulAction.stabilizer W x₀ : Set W) := by
    intro y w hw
    ext w'
    rw [Set.mem_ofPred_eq, mem_leftCoset_iff, SetLike.mem_coe, MulAction.mem_stabilizer_iff,
      mul_smul, inv_smul_eq_iff, hw]
  -- (c) every fibre has the cardinality of the stabilizer
  have hfib : ∀ y : {y // y ∈ D.orbit x},
      Nat.card {w : W // w • x₀ = y} = Nat.card (MulAction.stabilizer W x₀) := by
    intro y
    obtain ⟨w, hw⟩ := honto y
    apply Nat.card_congr
    refine
      { toFun := fun w' => ⟨w⁻¹ * w'.1, ?_⟩
        invFun := fun s => ⟨w * s.1, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · rw [MulAction.mem_stabilizer_iff, mul_smul, w'.2, ← hw, inv_smul_smul]
    · have hs : s.1 • x₀ = x₀ := MulAction.mem_stabilizer_iff.mp s.2
      rw [mul_smul, hs, hw]
    · intro w'
      apply Subtype.ext
      simp
    · intro s
      apply Subtype.ext
      simp
  refine ⟨⟨⟨MulAction.stabilizer W x₀, fun w => MulAction.mem_stabilizer_iff⟩, hcoset, hfib, ?_⟩, ?_⟩
  · -- (d) counting
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (Equiv.sigmaFiberEquiv (fun w : W => w • x₀)),
      Nat.card_sigma]
    simp only [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_coe]
  · intro g hg
    have key : ∀ (l : List (Fin D.moveCount)) (w : W) (z : D.Object), (w • x₀).val = z.val →
        ((l.foldl (fun h j => g j * h) w) • x₀).val = (l.foldl (fun y j => D.move j y) z).val := by
      intro l
      induction l with
      | nil => intro w z h; simpa using h
      | cons j l ih =>
        intro w z h
        simp only [List.foldl_cons]
        apply ih
        rw [hg, h, moveBits, dif_pos z.2]
    have main : ∀ (l : List (Fin D.moveCount)) (y : {y // y ∈ D.orbit x}),
        (applyWord D l x).val = y.val → wordProduct g l • x₀ = y := by
      intro l y hy
      apply Subtype.ext
      rw [← hy]
      exact key l 1 x (by rw [one_smul]; exact hx₀)
    exact ⟨main, fun path hpath y => main (path y) y (hpath y)⟩
