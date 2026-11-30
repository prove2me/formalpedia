-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.exists_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:00:46.341588+00:00
-- url     : https://prove2.me/submissions/dc565488-109b-4999-8b11-019872ca99eb

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {Lt : Letters (Fin N)} {B : Fin N → ℕ} [Finite (TIdx r N Lt B)] :
    ∃ Bd : ℤ, ∀ (P : PPath r N Lt B) (I : ℤ → Finset (Fin r)), IsSt P.mu I →
      ∀ i a, -Bd ≤ P.mu i a ∧ P.mu i a ≤ Bd := by
  obtain ⟨Bd, hBd⟩ := (Set.finite_range
    (fun y : TIdx r N Lt B × Fin (N + 1) × Fin r => |y.1.1.1.mu y.2.1 y.2.2|)).bddAbove
  exact ⟨Bd, fun P I h i a => abs_le.1 (hBd ⟨((⟨(P, I), h⟩ : TIdx r N Lt B), i, a), rfl⟩)⟩
end Formalism.MainNotions.ColumnSystems.Pf
