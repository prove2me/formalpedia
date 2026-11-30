-- Prove2me | Theorems.hex_27.hex_09.Thm_P2M_ReciprocityTheory_AnForm_R_AffPres_isAffineOpen_V__9cca420f009a
-- name    : P2M_ReciprocityTheory_AnForm_R_AffPres_isAffineOpen_V__9cca420f009a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:42:02.863722+00:00
-- url     : https://prove2.me/theorems/270934fa-1343-4482-ae96-bee81afca63a
-- title:
--   P2 M Reciprocity Theory An Form R Aff Pres is Affine Open V  9cca420f009a: P2 M Reciprocity Theory An Form R Aff Pres is Affine Open V  9cca420f009a
-- statement:
--   The P2 M Reciprocity Theory An Form R Aff Pres is Affine Open V  9cca420f009a construction uses the P2 M Reciprocity Theory An Form R Aff Pres is Affine Open V  9cca420f009a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/EvalValChartCoord.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/EvalValChartCoord.lean#L26-L28

import Definitions.hex_ab.hex_96.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_MemBasicOpenSecHomIff
import Definitions.hex_01.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BijOnClosedPointsOfIsIso
import Definitions.hex_83.hex_ca.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjDehom
import Definitions.hex_6d.hex_4f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_EvalValChartCoord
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
open ReciprocityTheory.AnForm.R.AffPres
variable {W : Scheme.{0}} {s : W ⟶ Spec (.of ℂ)} (P : AffPres s)

theorem P2M_ReciprocityTheory_AnForm_R_AffPres_isAffineOpen_V__9cca420f009a : IsAffineOpen P.V := by sorry

alias «ReciprocityTheory».«AnForm».«R».«AffPres».«isAffineOpen_V'» := P2M_ReciprocityTheory_AnForm_R_AffPres_isAffineOpen_V__9cca420f009a
