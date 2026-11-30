-- Prove2me | Theorems.hex_20.hex_dd.Thm_P2M_ReciprocityTheory_AnForm_R_sameOrbit_symm__8683540e01ce
-- name    : P2M_ReciprocityTheory_AnForm_R_sameOrbit_symm__8683540e01ce
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:39:06.843456+00:00
-- url     : https://prove2.me/theorems/20dd4f98-3f83-53e6-8e31-b6e7a470109c
-- title:
--   P2 M Reciprocity Theory An Form R same Orbit symm  8683540e01ce: P2 M Reciprocity Theory An Form R same Orbit symm  8683540e01ce
-- statement:
--   The P2 M Reciprocity Theory An Form R same Orbit symm  8683540e01ce construction uses the P2 M Reciprocity Theory An Form R same Orbit symm  8683540e01ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsClosedOfChartIdeal.lean#L182-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsClosedOfChartIdeal.lean#L182-L185

import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_01.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BijOnClosedPointsOfIsIso
import Definitions.hex_e5.hex_6c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsBasicOpenCover
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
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

theorem P2M_ReciprocityTheory_AnForm_R_sameOrbit_symm__8683540e01ce {z z' : (Σ k, ι k) → ℂ} (h : SameOrbit z z') : SameOrbit z' z := by sorry

alias «ReciprocityTheory».«AnForm».«R».«sameOrbit_symm'» := P2M_ReciprocityTheory_AnForm_R_sameOrbit_symm__8683540e01ce
