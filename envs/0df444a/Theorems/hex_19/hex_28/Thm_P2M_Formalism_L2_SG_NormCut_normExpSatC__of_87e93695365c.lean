-- Prove2me | Theorems.hex_19.hex_28.Thm_P2M_Formalism_L2_SG_NormCut_normExpSatC__of_87e93695365c
-- name    : P2M_Formalism_L2_SG_NormCut_normExpSatC__of_87e93695365c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:25:22.368755+00:00
-- url     : https://prove2.me/theorems/1928fbec-eb21-5b38-85a6-c7b96cc2eb21
-- title:
--   P2 M Formalism L2 SG Norm Cut norm Exp Sat C  of 87e93695365c: P2 M Formalism L2 SG Norm Cut norm Exp Sat C  of 87e93695365c
-- statement:
--   The P2 M Formalism L2 SG Norm Cut norm Exp Sat C  of 87e93695365c construction uses the P2 M Formalism L2 SG Norm Cut norm Exp Sat C  of 87e93695365c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormClosed.lean#L53-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormClosed.lean#L53-L67

import Mathlib
import Definitions.hex_05.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormLinks
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_63.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsColLatRepS
import Definitions.hex_5c.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNMul
import Definitions.hex_1e.hex_c0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NormHSBlocks
import Definitions.hex_95.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_L2_SG_NormCut_normExpSatC__of_87e93695365c (hCL : NeatC) (hO : LeviOntoC) (hM : MassAC) (hS : SatGramC') : NormExpSatC' := by sorry

alias «Formalism».«L2».«SG».«NormCut».«normExpSatC'_of» := P2M_Formalism_L2_SG_NormCut_normExpSatC__of_87e93695365c
