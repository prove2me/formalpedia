-- Prove2me | solution 1 for GlobalTheory.isSS_of_sSup_irreducible_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:46:03.109583+00:00
-- url     : https://prove2.me/submissions/bf7a6632-fa54-4927-98b4-9f83764f191e

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_72.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfSimpleSSup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {k Γ : Type} [Field k] [Group Γ] {V : Type}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k Γ V)
    (S : Set (Submodule k V))
    (hS : ∀ U ∈ S, Stable ρ U ∧ ∀ U' : Submodule k V, U' ≤ U → Stable ρ U' → U' = ⊥ ∨ U' = U)
    (htop : sSup S = ⊤) : IsSS ρ := by
  have hsup : ∀ A B : Submodule k V, Stable ρ A → Stable ρ B → Stable ρ (A ⊔ B) := by
    intro A B hA hB g v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact Submodule.add_mem_sup (hA g a ha) (hB g b hb)
  intro W hW
  obtain ⟨W', ⟨hst, hdis⟩, hmax⟩ :=
    (wellFounded_gt (α := Submodule k V)).has_min {X | Stable ρ X ∧ Disjoint W X}
      ⟨⊥, fun g v hv => by
        rw [(Submodule.mem_bot k).1 hv, map_zero]; exact Submodule.zero_mem _, disjoint_bot_right⟩
  refine ⟨W', hst, hdis, ?_⟩
  rw [codisjoint_iff, eq_top_iff, ← htop, sSup_le_iff]
  intro U hU
  obtain ⟨hUst, hUirr⟩ := hS U hU
  rcases hUirr (U ⊓ (W ⊔ W')) inf_le_left
      (fun g v hv => ⟨hUst g v hv.1, hsup W W' hW hst g v hv.2⟩) with h | h
  · have hd : Disjoint W (W' ⊔ U) :=
      hdis.disjoint_sup_right_of_disjoint_sup_left (by rw [disjoint_comm]; exact disjoint_iff.2 h)
    have hle : ¬ W' < W' ⊔ U := hmax _ ⟨hsup W' U hst hUst, hd⟩
    have heq : W' = W' ⊔ U := eq_of_le_of_not_lt le_sup_left hle
    exact (le_sup_right.trans heq.ge).trans le_sup_right
  · exact h.ge.trans inf_le_right
end GlobalTheory
