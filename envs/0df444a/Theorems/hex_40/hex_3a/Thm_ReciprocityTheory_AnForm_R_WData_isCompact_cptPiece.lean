-- Prove2me | Theorems.hex_40.hex_3a.Thm_ReciprocityTheory_AnForm_R_WData_isCompact_cptPiece
-- name    : ReciprocityTheory.AnForm.R.WData.isCompact_cptPiece
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:34:51.946668+00:00
-- url     : https://prove2.me/theorems/403a3486-0235-5ca8-af9a-24dbb729e59c
-- title:
--   WData: is Compact cpt Piece
-- statement:
--   The WData construction uses the is Compact cpt Piece property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/NormEvalLeOfVarsSubset.lean#L39-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/NormEvalLeOfVarsSubset.lean#L39-L98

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

theorem ReciprocityTheory.AnForm.R.WData.isCompact_cptPiece (c : w.Idx) : IsCompact (w.cptPiece c) := by sorry
