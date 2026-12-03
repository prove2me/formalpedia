-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Relay.btOrder_isHopfOrder_noetherian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:34:29.767976+00:00
-- url     : https://prove2.me/submissions/fcceddc0-cc8a-4961-a2c1-11f70b763e2c

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_83.hex_6e.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_BtHopf
import Definitions.hex_88.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderIsHopfOrderNoetherian
import Theorems.hex_fd.hex_79.Thm_PositivityTheory_UnitarySelfGeneration_bt_hopf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.CompanionTheory.Relay
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T), IsHopfOrder (Γ.btOrder ⊤) := by
  first | exact @PositivityTheory.UnitarySelfGeneration.bt_hopf | exact PositivityTheory.UnitarySelfGeneration.bt_hopf
end _root_.GlobalTheory.CompanionTheory.Relay
