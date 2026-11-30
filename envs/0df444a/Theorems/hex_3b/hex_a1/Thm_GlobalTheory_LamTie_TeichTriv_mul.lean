-- Prove2me | Theorems.hex_3b.hex_a1.Thm_GlobalTheory_LamTie_TeichTriv_mul
-- name    : GlobalTheory.LamTie.TeichTriv.mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:42:39.342525+00:00
-- url     : https://prove2.me/theorems/3ba18441-aab8-5792-b367-c037e9a303d3
-- title:
--   Teich Triv: mul
-- statement:
--   The Teich Triv construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NotTeichTrivOfIsDelta.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NotTeichTrivOfIsDelta.lean#L55-L56

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotTeichTrivOfIsDelta
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom
open GlobalTheory GlobalTheory.LamTie
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
variable {H} {χ χ' : Formalism.L2.Host.HChar H.E}
open GlobalTheory.LamTie.TeichTriv

theorem GlobalTheory.LamTie.TeichTriv.mul (h : TeichTriv H χ) (h' : TeichTriv H χ') : TeichTriv H (χ * χ') := by sorry
