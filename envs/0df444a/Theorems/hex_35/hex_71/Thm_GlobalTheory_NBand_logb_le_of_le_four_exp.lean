-- Prove2me | Theorems.hex_35.hex_71.Thm_GlobalTheory_NBand_logb_le_of_le_four_exp
-- name    : GlobalTheory.NBand.logb_le_of_le_four_exp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:34:33.51062+00:00
-- url     : https://prove2.me/theorems/3571052c-fb8e-58d1-9ca5-39529c805ea0
-- title:
--   NBand: logb le of le four exp
-- statement:
--   The NBand construction uses the logb le of le four exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalBoundTableFromDataBandCondition.lean#L18-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalBoundTableFromDataBandCondition.lean#L18-L34

import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_3f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableFromDataBandCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open GlobalTheory GlobalTheory.NBand

theorem GlobalTheory.NBand.logb_le_of_le_four_exp {l : ℕ} (hl : (11 : ℝ) ≤ l) {large₂ h : ℝ} (hL : 1 ≤ large₂) (h0 : 0 ≤ h)
    (hh : h ≤ 4 * Real.exp large₂) : Real.logb l h ≤ large₂ := by sorry
