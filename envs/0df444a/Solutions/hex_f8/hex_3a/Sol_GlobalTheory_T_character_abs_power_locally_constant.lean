-- Prove2me | solution 1 for GlobalTheory.T.character_abs_power_locally_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:19.451486+00:00
-- url     : https://prove2.me/submissions/d2cfe028-9ed3-485b-9116-6c5ced40eecf

import Mathlib
import Definitions.hex_4c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAbsPowerLocallyConstant
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_08.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAbsPowerLocallyConstantStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_38.hex_57.Thm_GlobalTheory_LocConstChar_isLocallyConstant_char_absPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ν : Chr F E), Continuous ν →
    ∀ (z : ℕ) (v : Pl F), IsLocallyConstant (fun l : idelesAt E (evFin F v) => (ν l.1 : ℂ) * ((absE F E l.1 : ℝ) : ℂ) ^ z) := by
  first | exact @GlobalTheory.LocConstChar.isLocallyConstant_char_absPow | exact GlobalTheory.LocConstChar.isLocallyConstant_char_absPow | (intros; apply GlobalTheory.LocConstChar.isLocallyConstant_char_absPow <;> assumption)
end _root_.GlobalTheory.T
