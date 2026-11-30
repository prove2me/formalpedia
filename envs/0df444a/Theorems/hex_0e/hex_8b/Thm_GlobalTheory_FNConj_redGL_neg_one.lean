-- Prove2me | Theorems.hex_0e.hex_8b.Thm_GlobalTheory_FNConj_redGL_neg_one
-- name    : GlobalTheory.FNConj.redGL_neg_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:11:06.654548+00:00
-- url     : https://prove2.me/theorems/0e8b428b-6dfd-5013-bf62-f3f48edcdbcc
-- title:
--   FNConj: red GL neg one
-- statement:
--   The FNConj construction uses the red GL neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ShimuraReciprocityConjugateFormLevel.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ShimuraReciprocityConjugateFormLevel.lean#L29-L31

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_5e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSLTwoPermutedModularFamilyAlgebraClosure
import Definitions.hex_bf.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QExpansionsCoeffwiseConjugateRingClosure
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModularGroupRowVecAndConjRightActions
import Definitions.hex_4b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QConjTorsion
import Definitions.hex_26.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VactVmul
import Definitions.hex_d0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSlTwoPermutedModularFamilyOfLevelStatement
import Definitions.hex_a5.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateModularFamilyAlongSeparatingFamilyStatement
import Definitions.hex_21.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsWeierstrassPFamilySeparatingGl2ZModStatement
import Definitions.hex_ba.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ShimuraReciprocityConjugateFormLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.FNConj

theorem GlobalTheory.FNConj.redGL_neg_one (N : ℕ) : redGL N (-1) = -1 := by sorry
