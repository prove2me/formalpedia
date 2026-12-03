-- Prove2me | solution 1 for GlobalTheory.T.exists_torusExtensionPoint_of_integralModelPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:29:02.894478+00:00
-- url     : https://prove2.me/submissions/2775a850-d13b-4cf4-9746-0fde7a31eb49

import Mathlib
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusExtensionPointOfIntegralModelPoint
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_80.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusExtensionPointOfIntegralModelPointStatement
import Theorems.hex_c2.hex_28.Thm_GlobalTheory_IntegralGt_exists_lev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.UT.LL → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (u : ρ.UTest p y₀) (c : Sp (OO p) ⟶ u.G.left), c ≫ u.G.hom = spMap u.j → ∃ g, u.Lev c g := by
  first | exact @GlobalTheory.IntegralGt.exists_lev | exact GlobalTheory.IntegralGt.exists_lev | (intros; apply GlobalTheory.IntegralGt.exists_lev <;> assumption)
end _root_.GlobalTheory.T
