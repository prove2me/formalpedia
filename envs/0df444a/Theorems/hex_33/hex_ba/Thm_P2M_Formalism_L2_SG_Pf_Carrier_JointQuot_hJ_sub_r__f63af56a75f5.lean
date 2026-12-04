-- Prove2me | Theorems.hex_33.hex_ba.Thm_P2M_Formalism_L2_SG_Pf_Carrier_JointQuot_hJ_sub_r__f63af56a75f5
-- name    : P2M_Formalism_L2_SG_Pf_Carrier_JointQuot_hJ_sub_r__f63af56a75f5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:29:53.08809+00:00
-- url     : https://prove2.me/theorems/33baf9f9-701d-5a92-a72a-4050373b890c
-- title:
--   P2 M Formalism L2 SG Pf Carrier Joint Quot h J sub r  f63af56a75f5: P2 M Formalism L2 SG Pf Carrier Joint Quot h J sub r  f63af56a75f5
-- statement:
--   The P2 M Formalism L2 SG Pf Carrier Joint Quot h J sub r  f63af56a75f5 construction uses the P2 M Formalism L2 SG Pf Carrier Joint Quot h J sub r  f63af56a75f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotStVFix.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotStVFix.lean#L19-L21

import Mathlib
import Definitions.hex_63.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVKer
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
import Definitions.hex_5e.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVFix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj
variable {n r : ℕ} (ε : Fin n → Bool)

theorem P2M_Formalism_L2_SG_Pf_Carrier_JointQuot_hJ_sub_r__f63af56a75f5 (x a b : Fin n → ℂ) :
    Formalism.L2.SG.HidaSetting.hJ ε x (a - b) = Formalism.L2.SG.HidaSetting.hJ ε x a - Formalism.L2.SG.HidaSetting.hJ ε x b := by sorry

alias «Formalism».«L2».«SG».«Pf».«Carrier».«JointQuot».«hJ_sub_r'» := P2M_Formalism_L2_SG_Pf_Carrier_JointQuot_hJ_sub_r__f63af56a75f5
