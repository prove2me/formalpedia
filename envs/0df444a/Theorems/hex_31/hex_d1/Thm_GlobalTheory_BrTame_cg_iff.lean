-- Prove2me | Theorems.hex_31.hex_d1.Thm_GlobalTheory_BrTame_cg_iff
-- name    : GlobalTheory.BrTame.cg_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:52:01.795652+00:00
-- url     : https://prove2.me/theorems/31d1ee75-8c20-592f-ac41-0a895233f0ef
-- title:
--   Br Tame: cg iff
-- statement:
--   The Br Tame construction uses the cg iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameCochainCocycleExtension.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameCochainCocycleExtension.lean#L20-L20

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_03.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTorsionQuotientConjInvariantDecompositionStatement
import Definitions.hex_02.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CyclotomicCharCongruentOneOnDecompositionGroupStatement
import Definitions.hex_29.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImportsAlt
import Definitions.hex_f1.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameCochainCocycleExtension
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.BrTame
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.BrTame.cg_iff {n : ℕ} {a b : Qbar l} : Cg n a b ↔ a - b ∈ ballSub (l := l) ‖((l : ℕ) : Qbar l) ^ n‖ (norm_nonneg _) := by sorry
