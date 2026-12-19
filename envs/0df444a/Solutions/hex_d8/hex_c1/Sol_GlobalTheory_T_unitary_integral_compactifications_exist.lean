-- Prove2me | solution 1 for GlobalTheory.T.unitary_integral_compactifications_exist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T18:59:16.794872+00:00
-- url     : https://prove2.me/submissions/052815e5-1a30-4f6d-95a4-513b65b2ffa8

import Mathlib
import Definitions.hex_e7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIntegralCompactificationsExist
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_a1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIntegralCompactificationsExistStatement
import Theorems.hex_66.hex_34.Thm_GlobalTheory_UPoinc_uMinSt_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : UMinSt := by
  first | exact @GlobalTheory.UPoinc.uMinSt_holds | exact GlobalTheory.UPoinc.uMinSt_holds | (intros; apply GlobalTheory.UPoinc.uMinSt_holds <;> assumption)
end _root_.GlobalTheory.T
