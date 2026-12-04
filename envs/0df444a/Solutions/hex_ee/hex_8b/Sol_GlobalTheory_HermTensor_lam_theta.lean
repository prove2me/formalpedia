-- Prove2me | solution 1 for GlobalTheory.HermTensor.lam_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:08:10.313592+00:00
-- url     : https://prove2.me/submissions/da0b4143-232e-44f3-80c2-f13abffbf76d

import Mathlib
import Definitions.hex_57.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PullRigIsSymmetric
import Definitions.hex_c2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemUnitaryGroupIffIsIsometry
import Definitions.hex_17.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfUnimodular
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLeftInverse
import Definitions.hex_bf.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaCubIsPullCubical
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_HermTensor_lam_bi
import Theorems.hex_57.hex_e2.Thm_GlobalTheory_HermTensor_cls_theta
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Serre GlobalTheory.CechPic GlobalTheory.HermTensorLB GlobalTheory.HomComb
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.HermTensor
variable {S : Scheme.{0}} {G A T T' : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj A] [IsCommMonObj A]
variable {O : Type} [CommRing O] [StarRing O] {M : Type} [AddCommGroup M] [Module O M]
  {a : OAct O G} {b : OAct O A} (t : IsTensor A b G a M) (P : Summand O M) (h : HermForm O M)
variable {L : RigLB G} (c : CubicalStr G L) (hadj : IsAdj a L.L) {w : O} (hw : w + star w = 1)
include c hadj hw
namespace GlobalTheory.HermTensor
theorem _root_.solution (x z : T ⟶ A) : lam (cls _ (theta t P h w L).isLB) x z = bi t P h (cls L.L L.isLB) x z := by
  rw [cls_theta, lam_bi t P h L.isLB ⟨c.t, c.isGen⟩ hadj hw]
end GlobalTheory.HermTensor
