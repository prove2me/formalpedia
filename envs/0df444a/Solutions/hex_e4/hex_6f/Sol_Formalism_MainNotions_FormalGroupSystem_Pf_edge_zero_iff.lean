-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.edge_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:00:42.920342+00:00
-- url     : https://prove2.me/submissions/59b95906-8081-47af-93f5-8ec61b72d195

import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {v : Fin P.nV} {L L'' : Submodule (P.W v) (Fin (P.m + 1) → P.Qq v)} :
    IsEdge p (P.n' v) 0 ⟨L'', L⟩ ↔ IsLattice (P.W v) L ∧ L'' = L := by
  constructor
  · rintro ⟨_, h2, h3, _, h5⟩
    refine ⟨h2, le_antisymm h3 ?_⟩
    rw [Nat.mul_zero, pow_zero, Nat.card_eq_one_iff_unique] at h5
    have h6 := (Submodule.Quotient.subsingleton_iff).1 h5.1
    intro x hx
    have : (⟨x, hx⟩ : L) ∈ Submodule.comap L.subtype L'' := by
      have h7 : Submodule.comap L.subtype L'' = ⊤ := h6
      rw [h7]
      exact Submodule.mem_top
    exact this
  · rintro ⟨h, rfl⟩
    refine ⟨h, h, le_rfl, fun x hx => Submodule.smul_mem _ _ hx, ?_⟩
    rw [Nat.mul_zero, pow_zero, Nat.card_eq_one_iff_unique]
    have h7 : Submodule.comap (L''.subtype) L'' = ⊤ := Submodule.comap_subtype_self L''
    refine ⟨(Submodule.Quotient.subsingleton_iff).2 h7, ⟨0⟩⟩
end Formalism.MainNotions.FormalGroupSystem.Pf
