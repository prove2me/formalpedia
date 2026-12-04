-- Prove2me | Theorems.hex_3d.hex_96.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_ptPar_cons
-- name    : Formalism.L2.SG.Pf.Carrier.JointQuot.ptPar_cons
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:08:17.437+00:00
-- url     : https://prove2.me/theorems/3d96b955-ebb5-5ae5-8b8c-66c355c8cb5b
-- title:
--   Joint Quot: pt Par cons
-- statement:
--   The Joint Quot construction uses the pt Par cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotRel.lean#L158-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotRel.lean#L158-L159

import Mathlib
import Definitions.hex_1e.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuot
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_a0.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotRel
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
variable {K : Type*} [Zero K]

theorem Formalism.L2.SG.Pf.Carrier.JointQuot.ptPar_cons (t : K) (s : ℕ) (bs : List (K × ℕ)) (a : ℕ) :
    ptPar ((t, s) :: bs) a = if a < s then s - 1 - a else s + ptPar bs (a - s) := by sorry
