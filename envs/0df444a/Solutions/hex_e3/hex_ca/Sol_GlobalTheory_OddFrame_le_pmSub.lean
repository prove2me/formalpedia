-- Prove2me | solution 1 for GlobalTheory.OddFrame.le_pmSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:48:16.646807+00:00
-- url     : https://prove2.me/submissions/c809969e-50e2-4a56-be72-41f9d12be527

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_a2.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlusMinusCosetRepresentativesTwoMulCard

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
noncomputable section
open GlobalTheory GlobalTheory.OddFrame
namespace GlobalTheory.OddFrame
theorem _root_.solution (Γ : Subgroup SL(2, ℤ)) : Γ ≤ pmSub Γ := by
  intro g hg
  exact Or.inl hg
end GlobalTheory.OddFrame
