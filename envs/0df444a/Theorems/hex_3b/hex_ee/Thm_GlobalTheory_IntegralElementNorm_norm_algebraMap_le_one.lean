-- Prove2me | Theorems.hex_3b.hex_ee.Thm_GlobalTheory_IntegralElementNorm_norm_algebraMap_le_one
-- name    : GlobalTheory.IntegralElementNorm.norm_algebraMap_le_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T10:03:41.17746+00:00
-- url     : https://prove2.me/theorems/3bee02ba-fa76-5aa5-b668-ea9d19f3830f
-- title:
--   Integral Element Norm: norm algebra Map le one
-- statement:
--   The Integral Element Norm construction uses the norm algebra Map le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOneOfMem.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOneOfMem.lean#L8-L11

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_91.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_MinkAbs
import Definitions.hex_86.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PlaceDict
import Definitions.hex_d9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntegralElementNorm

theorem GlobalTheory.IntegralElementNorm.norm_algebraMap_le_one {l : ℕ} [Fact l.Prime] (a : ℤ_[l]) :
    ‖algebraMap ℤ_[l] (PadicAlgCl l) a‖ ≤ 1 := by sorry
