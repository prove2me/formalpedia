-- Prove2me | Theorems.hex_06.hex_cb.Thm_GlobalTheory_KZ_norm_sub_mul_add_le_of_ultrametric_replace
-- name    : GlobalTheory.KZ.norm_sub_mul_add_le_of_ultrametric_replace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T15:22:47.427456+00:00
-- url     : https://prove2.me/theorems/06cb1b56-935d-5203-976e-4ff36b598535
-- title:
--   KZ: norm sub mul add le of ultrametric replace
-- statement:
--   The KZ construction uses the norm sub mul add le of ultrametric replace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormSubMulAddLeOfUltrametricReplace.lean#L116-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormSubMulAddLeOfUltrametricReplace.lean#L116-L122

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_bf.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IwSys2
import Definitions.hex_c5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedCocycleKillsRoots
import Definitions.hex_0b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalConditionsIndependentOfPlaceOver
import Definitions.hex_30.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsPlaceOverRat
import Definitions.hex_80.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RatUnramToIntUnram
import Definitions.hex_d4.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameOfShCoc
import Definitions.hex_c4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlobOfShapiroSystem
import Definitions.hex_1c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameClassLimitOfNormCompatibleShapiroSystemStatement
import Definitions.hex_85.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameShapiroSystemLimitUnramifiedAwayFromLStatement
import Definitions.hex_7d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubMulAddLeOfUltrametricReplace
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.KZ

theorem GlobalTheory.KZ.norm_sub_mul_add_le_of_ultrametric_replace {l : ℕ} [Fact l.Prime] {a b c' d P : Qbar l} {ε : ℝ} (h1 : ‖a - (P * b + d)‖ ≤ ε)
    (h2 : ‖c' - b‖ ≤ ε) (hP : ‖P‖ ≤ 1) : ‖a - (P * c' + d)‖ ≤ ε := by sorry
