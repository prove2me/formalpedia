-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.bt_hopf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:32:38.50515+00:00
-- url     : https://prove2.me/submissions/43163303-2900-457a-9bce-8021fe2f4598

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_0c.hex_fd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfEx
import Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens
import Definitions.hex_77.hex_95.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcPull
import Definitions.hex_85.hex_9f.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_BtExistsBc
import Definitions.hex_83.hex_6e.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_BtHopf
import Theorems.hex_ac.hex_53.Thm_PositivityTheory_HtPt_Htat_bt_hopf_of
import Theorems.hex_57.hex_e9.Thm_PositivityTheory_HtPt_Htat_hens_normal
import Theorems.hex_4a.hex_02.Thm_PositivityTheory_HtPt_Htat_reg_pull
import Theorems.hex_d9.hex_8f.Thm_PositivityTheory_UnitarySelfGeneration_bt_exists_bc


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
open PositivityTheory PositivityTheory.UnitarySelfGeneration
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T), IsHopfOrder (Γ.btOrder ⊤) :=
  PositivityTheory.HtPt.Htat.bt_hopf_of PositivityTheory.HtPt.Htat.hens_normal PositivityTheory.UnitarySelfGeneration.bt_exists_bc PositivityTheory.HtPt.Htat.reg_pull
end PositivityTheory.UnitarySelfGeneration
