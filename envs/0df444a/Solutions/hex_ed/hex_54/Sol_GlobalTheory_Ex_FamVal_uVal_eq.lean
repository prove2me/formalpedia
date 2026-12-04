-- Prove2me | solution 1 for GlobalTheory.Ex.FamVal.uVal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:38:36.288664+00:00
-- url     : https://prove2.me/submissions/07e9a833-eef8-44ff-966b-810250624f6a

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Theorems.hex_d1.hex_f8.Thm_GlobalTheory_Ex_FamVal_pt_fst
import Theorems.hex_d3.hex_3a.Thm_GlobalTheory_Ex_FamVal_indicatorIdempotent_eq_add_sum
import Theorems.hex_43.hex_38.Thm_GlobalTheory_Ex_FamVal_th_eq
import Theorems.hex_8d.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_CubeCoordinateSums_th_eq
import Theorems.hex_13.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Semi_TorusInj_pt_fst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.FamVal
open ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N : NumD F} (ν : NumOf D F N) (z : Sp F)
namespace GlobalTheory.Ex.FamVal
theorem _root_.solution (k : ℕ) (α : N.X) (b x : N.A) :
    uVal D F k (ν.eX α) (ν.eA b) (pt ν x) z ν.J = un z (N.uV k (N.c α) b x) := by
  rw [uVal, ← Category.assoc, pt_fst, Category.id_comp, lift_snd, indicatorIdempotent_eq_add_sum, th_eq, NumB.uV, map_div, div_eq_mul_inv,
    cubN, cubN, map_prod]
  refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
  rw [← map_pow, ← map_mul, th_eq]
end GlobalTheory.Ex.FamVal
