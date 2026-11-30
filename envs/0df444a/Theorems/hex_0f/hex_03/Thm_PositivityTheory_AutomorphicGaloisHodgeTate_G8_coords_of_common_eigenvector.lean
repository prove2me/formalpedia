-- Prove2me | Theorems.hex_0f.hex_03.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_coords_of_common_eigenvector
-- name    : PositivityTheory.AutomorphicGaloisHodgeTate.G8.coords_of_common_eigenvector
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:23:26.492512+00:00
-- url     : https://prove2.me/theorems/0f03d186-6b8d-45b7-9fd4-cfcd7ecd3f6e
-- title:
--   G8: coords of common eigenvector
-- statement:
--   The G8 construction uses the coords of common eigenvector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/CubeCechEquivalences/CoordsOfCommonEigenvector.lean#L7-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/CubeCechEquivalences/CoordsOfCommonEigenvector.lean#L7-L19

import Definitions.hex_cb.hex_17.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_MemRangeOfSol
import Definitions.hex_32.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_CoordsOfCommonEigenvector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix TensorProduct
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8

theorem PositivityTheory.AutomorphicGaloisHodgeTate.G8.coords_of_common_eigenvector {k k' M M' I J : Type*} [Field k] [Field k'] [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k' M']
    [Fintype I] [DecidableEq I] (φ : k →+* k') (β : M →ₛₗ[φ] M') (c : Module.Basis I k M) (c' : Module.Basis I k' M')
    (hc : ∀ i, c' i = β (c i)) (T : J → Module.End k M) (S : J → Module.End k' M') (h : ∀ j x, β (T j x) = S j (β x))
    (θ : J → k') (x : M') (hx0 : x ≠ 0) (hx : ∀ j, S j x = θ j • x) :
    ∃ y : I → k', y ≠ 0 ∧ ∀ j, (LinearMap.toMatrix c c (T j)).map φ *ᵥ y = θ j • y := by sorry
