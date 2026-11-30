-- Prove2me | Theorems.hex_27.hex_04.Thm_ReciprocityTheory_AnForm_R_WData_exists_cptPiece
-- name    : ReciprocityTheory.AnForm.R.WData.exists_cptPiece
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:27:43.996572+00:00
-- url     : https://prove2.me/theorems/2704ad14-3d99-5671-9edd-ccbf6d61b063
-- title:
--   WData: exists cpt Piece
-- statement:
--   The WData construction uses the exists cpt Piece property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/NormEvalLeOfVarsSubset.lean#L100-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/NormEvalLeOfVarsSubset.lean#L100-L151

import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Definitions.hex_f2.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_NormEvalLeOfVarsSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
open ReciprocityTheory.AnForm.R.WData
variable (w : WData P D hP)

theorem ReciprocityTheory.AnForm.R.WData.exists_cptPiece (x : w.M) : ∃ c, x ∈ w.cptPiece c := by sorry
