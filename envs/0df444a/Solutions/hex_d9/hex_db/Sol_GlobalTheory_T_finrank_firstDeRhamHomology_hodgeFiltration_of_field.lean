-- Prove2me | solution 1 for GlobalTheory.T.finrank_firstDeRhamHomology_hodgeFiltration_of_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:25:52.165127+00:00
-- url     : https://prove2.me/submissions/9d4c78de-0e8a-4ca8-94a8-616f00e4174a

import Mathlib
import Definitions.hex_e3.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFirstDeRhamHomologyHodgeFiltrationOfField
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_69.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFirstDeRhamHomologyHodgeFiltrationOfFieldStatement
import Theorems.hex_55.hex_af.Thm_GlobalTheory_finrank_HdR_Fil_of_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cris GlobalTheory.DeRham
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.AbelianDeRham.Free → GlobalTheory.Published.AbelianDeRham.Hodge → ∀ (k : Type) [Field k] (A : Over (Sp k)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → FiniteDimensional k (HdR A) ∧ Module.finrank k (HdR A) = 2 * g ∧ Module.finrank k (Fil A) = g := by
  first | exact @GlobalTheory.finrank_HdR_Fil_of_field | exact GlobalTheory.finrank_HdR_Fil_of_field | (intros; apply GlobalTheory.finrank_HdR_Fil_of_field <;> assumption)
end _root_.GlobalTheory.T
