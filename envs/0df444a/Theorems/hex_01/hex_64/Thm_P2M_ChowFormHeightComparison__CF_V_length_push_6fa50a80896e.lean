-- Prove2me | Theorems.hex_01.hex_64.Thm_P2M_ChowFormHeightComparison__CF_V_length_push_6fa50a80896e
-- name    : P2M_ChowFormHeightComparison__CF_V_length_push_6fa50a80896e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:44.348959+00:00
-- url     : https://prove2.me/theorems/01649c4a-8f99-5724-9658-de3fb5d6ff6d
-- title:
--   P2 M Chow Form Height Comparison  CF V length push 6fa50a80896e: P2 M Chow Form Height Comparison  CF V length push 6fa50a80896e
-- statement:
--   The P2 M Chow Form Height Comparison  CF V length push 6fa50a80896e construction uses the P2 M Chow Form Height Comparison  CF V length push 6fa50a80896e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/RangeOfMemSupportPush.lean#L44-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/RangeOfMemSupportPush.lean#L44-L55

import Definitions.hex_d4.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberEqGenericRankMulProjCurve
import Definitions.hex_53.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowVanishingIdealLeAnnihilator
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_4c.hex_2e.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_RangeOfMemSupportPush
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.VB
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.V
variable {X Y : Scheme.{0}} (i : Y ⟶ X) [IsClosedImmersion i] (G : Y.Modules)

theorem P2M_ChowFormHeightComparison__CF_V_length_push_6fa50a80896e (y : Y) :
    Module.length (X.presheaf.stalk (i y)) (((Scheme.Modules.pushforward i).obj G).presheaf.stalk (i y) :) =
      Module.length (Y.presheaf.stalk y) (G.presheaf.stalk y :) := by sorry

alias «ChowFormHeightComparison₂».«CF».«V».«length_push» := P2M_ChowFormHeightComparison__CF_V_length_push_6fa50a80896e
