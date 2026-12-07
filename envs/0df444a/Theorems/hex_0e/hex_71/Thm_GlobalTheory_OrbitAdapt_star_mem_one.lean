-- Prove2me | Theorems.hex_0e.hex_71.Thm_GlobalTheory_OrbitAdapt_star_mem_one
-- name    : GlobalTheory.OrbitAdapt.star_mem_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:07:19.707563+00:00
-- url     : https://prove2.me/theorems/0e714802-c271-52b0-8297-6642a5904769
-- title:
--   Orbit Adapt: star mem one
-- statement:
--   The Orbit Adapt construction uses the star mem one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortRuleChangeMat.lean#L157-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortRuleChangeMat.lean#L157-L161

import Mathlib
import Definitions.hex_19.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortRuleChangeOfCongr
import Definitions.hex_d2.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAdaptedCongr
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumsSpan
import Definitions.hex_da.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortRuleChangeMat
import Theorems.hex_85.hex_29.Thm_Formalism_L2_DIV_CSD_star_mem_one
import Theorems.hex_bc.hex_25.Thm_GlobalTheory_ExtensionResolution_star_mem_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory GlobalTheory.OrbitAdapt
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence GlobalTheory.ShortMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.OrbitAdapt.star_mem_one (D : D7) {x : D.host.E} (hx : x ∈ (1 : Submodule (𝓞 D.host.E) D.host.E)) :
    star x ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) := by sorry
