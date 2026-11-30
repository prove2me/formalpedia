-- Prove2me | solution 1 for PvsNP.accepting_graft_label_count
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T10:52:24.497722+00:00
-- url     : https://prove2.me/submissions/06ef53fd-b082-44c8-9f0c-b917ff084940

import Mathlib

set_option autoImplicit false

namespace ReplacementLabelSubmission

variable {Local Exterior Label Syndrome : Type} [AddRightCancelSemigroup Syndrome]

/-- Distinct local syndromes have different residual decision predicates
when every local pattern can appear in an accepting completion. -/
theorem local_syndrome_eq_of_same_label
    (encode : Local → Label) (inside : Local → Syndrome) (outside : Exterior → Syndrome)
    (target : Syndrome) (completes : ∀ x, ∃ e, inside x + outside e = target)
    (safe : ∀ x y, encode x = encode y → ∀ e,
      inside x + outside e = target → inside y + outside e = target)
    {x y : Local} (same : encode x = encode y) : inside x = inside y := by
  obtain ⟨e, accept⟩ := completes x
  exact add_right_cancel (accept.trans (safe x y same e accept).symm)

/-- Universal replacement labels have at least as many values as the
local syndrome, even if the labels themselves are arbitrary. -/
theorem label_range_card_ge_syndrome_range_card [Finite Local]
    (encode : Local → Label) (inside : Local → Syndrome) (outside : Exterior → Syndrome)
    (target : Syndrome) (completes : ∀ x, ∃ e, inside x + outside e = target)
    (safe : ∀ x y, encode x = encode y → ∀ e,
      inside x + outside e = target → inside y + outside e = target) :
    Nat.card (Set.range inside) ≤ Nat.card (Set.range encode) := by
  classical
  let representative (s : Set.range inside) : Local := Classical.choose s.property
  have presents (s : Set.range inside) : inside (representative s) = s.val :=
    Classical.choose_spec s.property
  let injection (s : Set.range inside) : Set.range encode :=
    ⟨encode (representative s), ⟨representative s, rfl⟩⟩
  apply Nat.card_le_card_of_injective injection
  intro a b equal
  have same : encode (representative a) = encode (representative b) :=
    congrArg Subtype.val equal
  exact Subtype.ext ((presents a).symm.trans
    ((local_syndrome_eq_of_same_label encode inside outside target completes safe same).trans
      (presents b)))

/-- A graft label may depend on the full accepting completion. -/
theorem accepting_graft_label_count [Finite Label]
    (encode : Local → Exterior → Label) (inside : Local → Syndrome)
    (outside : Exterior → Syndrome) (target : Syndrome)
    (completes : ∀ x, ∃ e, inside x + outside e = target)
    (safe : ∀ x y e f, inside x + outside e = target → inside y + outside f = target →
      encode x e = encode y f → inside y + outside e = target) :
    Nat.card (Set.range inside) ≤
      Nat.card {label : Label // ∃ x e, inside x + outside e = target ∧ encode x e = label} := by
  classical
  let representative (s : Set.range inside) : Local := Classical.choose s.property
  have presents (s : Set.range inside) : inside (representative s) = s.val :=
    Classical.choose_spec s.property
  let exterior (s : Set.range inside) : Exterior := Classical.choose (completes (representative s))
  have accepts (s : Set.range inside) :
      inside (representative s) + outside (exterior s) = target :=
    Classical.choose_spec (completes (representative s))
  let injection (s : Set.range inside) :
      {label : Label // ∃ x e, inside x + outside e = target ∧ encode x e = label} :=
    ⟨encode (representative s) (exterior s), ⟨representative s, exterior s, accepts s, rfl⟩⟩
  apply Nat.card_le_card_of_injective injection
  intro a b equal
  have same : encode (representative a) (exterior a) = encode (representative b) (exterior b) :=
    congrArg Subtype.val equal
  have grafts : inside (representative b) + outside (exterior a) = target :=
    safe (representative a) (representative b) (exterior a) (exterior b) (accepts a) (accepts b) same
  have sameSyndrome : inside (representative a) = inside (representative b) :=
    add_right_cancel ((accepts a).trans grafts.symm)
  exact Subtype.ext ((presents a).symm.trans (sameSyndrome.trans (presents b)))

end ReplacementLabelSubmission

theorem solution {Local Exterior Label Syndrome : Type} [AddRightCancelSemigroup Syndrome] [Finite Label]
    (encode : Local → Exterior → Label) (inside : Local → Syndrome)
    (outside : Exterior → Syndrome) (target : Syndrome)
    (completes : ∀ x, ∃ e, inside x + outside e = target)
    (safe : ∀ x y e f, inside x + outside e = target → inside y + outside f = target →
      encode x e = encode y f → inside y + outside e = target) :
    Nat.card (Set.range inside) ≤
      Nat.card {label : Label // ∃ x e, inside x + outside e = target ∧ encode x e = label} := by
  exact ReplacementLabelSubmission.accepting_graft_label_count encode inside outside target completes safe

#print axioms solution
