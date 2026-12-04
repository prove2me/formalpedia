-- Prove2me | Theorems.hex_32.hex_2c.Thm_GlobalTheory_TypeCharProduct_sum_comp_surj
-- name    : GlobalTheory.TypeCharProduct.sum_comp_surj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:41:54.129999+00:00
-- url     : https://prove2.me/theorems/322c77fb-3c09-5968-af7c-2a0a8d4f0c03
-- title:
--   Type Char Product: sum comp surj
-- statement:
--   The Type Char Product construction uses the sum comp surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInducedTypeCharEqProductList.lean#L39-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInducedTypeCharEqProductList.lean#L39-L51

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypeCharacterConjugateInverse
import Definitions.hex_0e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInducedTypeCharEqProductList
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel GlobalTheory.GLq
open scoped Classical
open GlobalTheory GlobalTheory.TypeCharProduct
variable {G L : Type} [Group G] [Fintype G] [Group L] [Fintype L]

theorem GlobalTheory.TypeCharProduct.sum_comp_surj (Q : Subgroup G) (π : Q →* L) (hπ : Function.Surjective π) (F : L → ℂ) :
    (Fintype.card L : ℂ) * ∑ q : Q, F (π q) = (Fintype.card Q : ℂ) * ∑ l, F l := by sorry
