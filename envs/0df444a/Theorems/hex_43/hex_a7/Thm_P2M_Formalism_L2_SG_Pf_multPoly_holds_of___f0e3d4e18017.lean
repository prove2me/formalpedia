-- Prove2me | Theorems.hex_43.hex_a7.Thm_P2M_Formalism_L2_SG_Pf_multPoly_holds_of___f0e3d4e18017
-- name    : P2M_Formalism_L2_SG_Pf_multPoly_holds_of___f0e3d4e18017
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:24:38.27014+00:00
-- url     : https://prove2.me/theorems/43a7051d-ec3e-511a-be08-e85ef0f0bba9
-- title:
--   P2 M Formalism L2 SG Pf mult Poly holds of   f0e3d4e18017: P2 M Formalism L2 SG Pf mult Poly holds of   f0e3d4e18017
-- statement:
--   The P2 M Formalism L2 SG Pf mult Poly holds of   f0e3d4e18017 construction uses the P2 M Formalism L2 SG Pf mult Poly holds of   f0e3d4e18017 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/IUnfold.lean#L795-L796
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/IUnfold.lean#L795-L796

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_b4.hex_02.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_ReductionTau
import Definitions.hex_4a.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_ExistsMulMulConjTransposeEqOne
import Definitions.hex_4c.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_FreeQuotientRank
import Definitions.hex_67.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_IUnfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH

theorem P2M_Formalism_L2_SG_Pf_multPoly_holds_of___f0e3d4e18017 {D : D7} (X : HidaSetting D) (hO : OmCover X.B.I) : Cut.MultPoly X := by sorry

alias «Formalism».«L2».«SG».«Pf».«multPoly_holds_of''» := P2M_Formalism_L2_SG_Pf_multPoly_holds_of___f0e3d4e18017
