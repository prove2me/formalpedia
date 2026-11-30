-- Prove2me | Theorems.hex_45.hex_d7.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero__22fb90303bdc
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero__22fb90303bdc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:56:12.626665+00:00
-- url     : https://prove2.me/theorems/45d7a163-47fe-5fdf-9bb3-1524965a6e93
-- title:
--   P2 M Reciprocity Theory Chart Restriction G DVR gs zero  22fb90303bdc: P2 M Reciprocity Theory Chart Restriction G DVR gs zero  22fb90303bdc
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G DVR gs zero  22fb90303bdc construction uses the P2 M Reciprocity Theory Chart Restriction G DVR gs zero  22fb90303bdc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/GenInj.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/GenInj.lean#L19-L20

import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ed.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThickTransComp
import Definitions.hex_90.hex_fe.Def_Lemmata_MiscLemmasN_Imports
import Definitions.hex_55.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem P2M_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero__22fb90303bdc {X Y : Scheme.{0}} (f : Y ⟶ X) (y : Y) (U : X.Opens) : gs f y U 0 = 0 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«DVR».«gs_zero'» := P2M_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero__22fb90303bdc
