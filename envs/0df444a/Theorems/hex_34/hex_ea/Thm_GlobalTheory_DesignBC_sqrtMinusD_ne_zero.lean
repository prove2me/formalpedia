-- Prove2me | Theorems.hex_34.hex_ea.Thm_GlobalTheory_DesignBC_sqrtMinusD_ne_zero
-- name    : GlobalTheory.DesignBC.sqrtMinusD_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:45:27.826503+00:00
-- url     : https://prove2.me/theorems/34ead25b-385b-5cee-a92f-6d679f36fa8f
-- title:
--   Design BC: sqrt Minus D ne zero
-- statement:
--   The Design BC construction uses the sqrt Minus D ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JointCondOfDefinite.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JointCondOfDefinite.lean#L34-L38

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_8d.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IrreducibilityOfTheoremThree
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointCondOfDefinite
import Theorems.hex_bb.hex_46.Thm_Formalism_IndefR_NX_sqrtMinusD_ne_zero
import Theorems.hex_55.hex_e3.Thm_Formalism_L2_Host_Frame_sqrtMinusD
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DesignBC
open Formalism.FrobeniusOrbits
variable (D : D7)

theorem GlobalTheory.DesignBC.sqrtMinusD_ne_zero : D.host.sqrtMinusD ≠ 0 := by sorry
