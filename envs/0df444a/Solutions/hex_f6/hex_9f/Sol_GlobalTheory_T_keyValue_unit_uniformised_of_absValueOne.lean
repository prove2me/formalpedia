-- Prove2me | solution 1 for GlobalTheory.T.keyValue_unit_uniformised_of_absValueOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:30:11.981205+00:00
-- url     : https://prove2.me/submissions/b402ae4f-8f01-490f-a040-03d52d36de81

import Mathlib
import Definitions.hex_b1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyValueUnitUniformisedOfAbsValueOne
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_d2.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyValueUnitUniformisedOfAbsValueOneStatement
import Theorems.hex_ad.hex_5a.Thm_GlobalTheory_KeyEven_keyTraitU_of_kapF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ κ : Rule, MBLow.KapF κ → KeyTraitU κ := by
  first | exact @GlobalTheory.KeyEven.keyTraitU_of_kapF | exact GlobalTheory.KeyEven.keyTraitU_of_kapF | (intros; apply GlobalTheory.KeyEven.keyTraitU_of_kapF <;> assumption)
end _root_.GlobalTheory.T
