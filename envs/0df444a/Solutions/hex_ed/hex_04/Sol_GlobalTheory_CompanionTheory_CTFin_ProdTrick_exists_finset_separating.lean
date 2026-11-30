-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.ProdTrick.exists_finset_separating
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:28:46.833375+00:00
-- url     : https://prove2.me/submissions/69470443-29d2-41de-ae36-c533ffdbe809

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_4a.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsFinsetSeparating
import Definitions.hex_34.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeparatelyFiniteDimFunctionsFinite
import Theorems.hex_e9.hex_5f.Thm_UpperTheory_Reformulated_B_Qp2_exists_finset_separating


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.ProdTrick
namespace GlobalTheory.CompanionTheory.CTFin.ProdTrick
theorem _root_.solution {X : Type} (V : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ V] :
    ∃ T : Finset X, ∀ v ∈ V, (∀ x ∈ T, v x = 0) → v = 0 :=
  _root_.UpperTheory.Reformulated.B.Qp2.exists_finset_separating V
end GlobalTheory.CompanionTheory.CTFin.ProdTrick
