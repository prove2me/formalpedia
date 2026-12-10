-- Prove2me | solution 1 for GlobalTheory.RayEv.kapExt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T09:18:56.82804+00:00
-- url     : https://prove2.me/submissions/59fb4cd7-0728-407e-9a84-335e4c2af333

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LogAbsVpOfNormalised
import Definitions.hex_56.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicColimitOfIsNilpotent
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLinearHomPull
import Definitions.hex_ed.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ApolarMonomial
import Definitions.hex_5a.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NatToBEquivariant
import Theorems.hex_59.hex_31.Thm_GlobalTheory_RayEv_contr_comp
import Theorems.hex_da.hex_89.Thm_GlobalTheory_RayEv_natToB_equivariant
import Theorems.hex_95.hex_9e.Thm_GlobalTheory_RegBound_contr_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.EigenSplit GlobalTheory.DeRham GlobalTheory.Cris
open Formalism.MainNotions.DIV.Cons (SCF intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RayEv
variable {O Λ : Type} [CommRing O] [CommRing Λ] {G B : Over (Sp O)} [GrpObj G] [IsCommMonObj G] [GrpObj B]
  [IsCommMonObj B] {a : OAct Λ G} {b : OAct Λ B}
variable {q : G ⟶ B} (hq : IsLinearHom a b q)
variable {L : LB B.left} (sp : PolSplit b L)
variable {C J : Type} [Field C] [Algebra O C] [DecidableEq J] {σ : J → Λ →+* C} (h : IsSplitting σ)
namespace GlobalTheory.RayEv
theorem _root_.solution (i : J) (u u' : Lie a) :
    kapExt hq sp h i u u' = kapAb sp h i (Lie.mapLinear hq u) (Lie.mapLinear hq u') :=
  contr_comp h (natToB_equivariant hq) _ i _ _
end GlobalTheory.RayEv
