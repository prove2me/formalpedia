-- Prove2me | solution 1 for GlobalTheory.ThetaCoord.lab_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:05:17.892296+00:00
-- url     : https://prove2.me/submissions/ab66992a-6a32-4a6d-8037-2acab0deeb15

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Theorems.hex_d5.hex_bf.Thm_GlobalTheory_VVRank_linComb_pow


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ThetaCoord
open CommPairing GlobalLift VVRank
variable {S : Scheme.{0}} {T T' : Over S}
variable {A : Over S} [GrpObj A] [IsCommMonObj A] {n M : ℕ} [NeZero M] {pt : Fin n → (T ⟶ A)}
omit [NeZero M]
namespace GlobalTheory.ThetaCoord
theorem _root_.solution (h : ∀ i, pt i ^ M = 1) (a : Fin n → ZMod M) : lab pt a ^ M = 1 := linComb_pow _ _ _ h
end GlobalTheory.ThetaCoord
