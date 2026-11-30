-- Prove2me | Theorems.hex_1e.hex_9f.Thm_Formalism_MainNotions_BridgeCS3dClosed_inputs_of
-- name    : Formalism.MainNotions.BridgeCS3dClosed.inputs_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T17:15:31.545753+00:00
-- url     : https://prove2.me/theorems/1e9faef4-ebd9-549c-a067-e6e0ca2fbf9f
-- title:
--   Bridge CS3d Closed: inputs of
-- statement:
--   The Bridge CS3d Closed construction uses the inputs of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DoubleCosetBesselBoundOfBesselUniq.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DoubleCosetBesselBoundOfBesselUniq.lean#L17-L18

import Definitions.hex_00.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyDoubleCosetBesselBoundOfGap
import Definitions.hex_97.hex_67.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NearParameterGap
import Definitions.hex_3f.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselFunctionalOfSigmaContinuity
import Definitions.hex_00.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecLowPf
import Definitions.hex_6f.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecInfPf
import Definitions.hex_86.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_Admissible
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DoubleCosetBesselBoundOfBesselUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCS3dClosed
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BridgeLemma₄
variable [Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow]

theorem Formalism.MainNotions.BridgeCS3dClosed.inputs_of (hDI : Formalism.FourierDecayAlt.ThreeDimData.DecInf) (hJ : PI.BesselMapUniq.BesselMapUniq) : Formalism.FourierDecayAlt.ThreeDimData.Inputs := by sorry
