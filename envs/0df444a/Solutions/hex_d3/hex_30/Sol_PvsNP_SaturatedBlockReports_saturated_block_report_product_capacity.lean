-- Prove2me | solution 1 for PvsNP.SaturatedBlockReports.saturated_block_report_product_capacity
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T06:58:38.327072+00:00
-- url     : https://prove2.me/submissions/d5a1f0ac-b455-4695-9f42-884ebe4ca8f4

import Mathlib

set_option autoImplicit false

namespace SaturatedSummaryProof

/-- On a diagonal accepted anchor, altering any one block loses acceptance.
If individual block reports jointly decide acceptance, every report must
separate each anchor from every other possible value of its own block. -/
theorem report_separates_saturated_anchor {Block Payload : Type}
    [DecidableEq Block] {Report : Block → Type}
    (accepted : (Block → Payload) → Prop) (anchors : Set Payload)
    (diagonal : ∀ a ∈ anchors, accepted (fun _ => a))
    (oneChange : ∀ a ∈ anchors, ∀ i (other : Payload), other ≠ a →
      ¬accepted (Function.update (fun _ => a) i other))
    (report : ∀ i, Payload → Report i)
    (determines : ∀ x y, (∀ i, report i (x i) = report i (y i)) → (accepted x ↔ accepted y)) :
    ∀ i a, a ∈ anchors → ∀ other, report i a = report i other → other = a := by
  intro i a present other collision
  by_contra distinct
  apply oneChange a present i other distinct
  apply (determines (fun _ => a) (Function.update (fun _ => a) i other) ?_).mp
    (diagonal a present)
  intro j
  by_cases same : j = i
  · subst j
    simpa using collision
  · simp [Function.update_of_ne same]

/-- The independent reports have at least one distinct joint value per
independent choice of a saturated anchor in each block. -/
theorem saturated_block_report_product_capacity {Block Payload : Type}
    [Fintype Block] [DecidableEq Block] [Fintype Payload] [DecidableEq Payload]
    {Report : Block → Type} [∀ i, DecidableEq (Report i)]
    (accepted : (Block → Payload) → Prop) (anchors : Finset Payload)
    (diagonal : ∀ a ∈ anchors, accepted (fun _ => a))
    (oneChange : ∀ a ∈ anchors, ∀ i (other : Payload), other ≠ a →
      ¬accepted (Function.update (fun _ => a) i other))
    (report : ∀ i, Payload → Report i)
    (determines : ∀ x y, (∀ i, report i (x i) = report i (y i)) → (accepted x ↔ accepted y)) :
    anchors.card ^ Fintype.card Block ≤
      (Finset.univ.image (fun x : Block → Payload => fun i => report i (x i))).card := by
  classical
  let joint (x : Block → Payload) := fun i => report i (x i)
  let values := Finset.univ.image joint
  let keep (x : Block → ↥anchors) : ↥values :=
    ⟨joint (fun i => (x i).val), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  have separate := report_separates_saturated_anchor accepted (↑anchors) diagonal oneChange report determines
  have injective : Function.Injective keep := by
    intro x y same
    funext i
    apply Subtype.ext
    exact (separate i (x i).val (x i).property (y i).val
      (congrFun (congrArg Subtype.val same) i)).symm
  simpa [Fintype.card_fun, values, joint] using Fintype.card_le_of_injective keep injective

end SaturatedSummaryProof

theorem solution {Block Payload : Type}
    [Fintype Block] [DecidableEq Block] [Fintype Payload] [DecidableEq Payload]
    {Report : Block → Type} [∀ i, DecidableEq (Report i)]
    (accepted : (Block → Payload) → Prop) (anchors : Finset Payload)
    (diagonal : ∀ a ∈ anchors, accepted (fun _ => a))
    (oneChange : ∀ a ∈ anchors, ∀ i (other : Payload), other ≠ a →
      ¬accepted (Function.update (fun _ => a) i other))
    (report : ∀ i, Payload → Report i)
    (determines : ∀ x y, (∀ i, report i (x i) = report i (y i)) → (accepted x ↔ accepted y)) :
    anchors.card ^ Fintype.card Block ≤
      (Finset.univ.image (fun x : Block → Payload => fun i => report i (x i))).card
    := by
  exact SaturatedSummaryProof.saturated_block_report_product_capacity accepted anchors diagonal oneChange report determines
