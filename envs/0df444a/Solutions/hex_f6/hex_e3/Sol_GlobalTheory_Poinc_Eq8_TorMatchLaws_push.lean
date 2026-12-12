-- Prove2me | solution 1 for GlobalTheory.Poinc.Eq8.TorMatchLaws.push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:09:00.746328+00:00
-- url     : https://prove2.me/submissions/c0b7a739-af01-43dd-a4bb-6996ad5ec6cd

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_77.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionClause
import Definitions.hex_4e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkBaseChange
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_9a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsoFreePerpLabelKernelWeights
import Definitions.hex_e3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtOntoDivisibleKernel
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_fd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorMatchIdOneMul
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_c8.hex_bd.Thm_GlobalTheory_LiePull_exists_pushEquiv
import Theorems.hex_90.hex_bf.Thm_GlobalTheory_ThetaBaseChange_grp_generic
import Theorems.hex_6b.hex_48.Thm_GlobalTheory_TorusModel_exists_pushEquiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
attribute [local instance] GlobalTheory.TorusExt.gtGroup
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 GlobalTheory.Poinc.Eq8.TorMatchLaws
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
namespace GlobalTheory.Poinc.Eq8.TorMatchLaws
theorem _root_.solution {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {D : DegData R (maximalIdeal R)} {A : PolAV (Sp (FractionRing R))}
    (U : Unif (maximalIdeal R) D A G) (F : Type) [Field F] [Algebra (FractionRing R) F] :
    ∃ e : (TFK (R := R) F ⟶ A.A) ≃* (Over.mk (jFK (R := R) F ≫ jK R) ⟶ G), ∀ x, (e x).left = x.left ≫ genMap U :=
  GlobalTheory.LiePull.exists_pushEquiv (GlobalTheory.ThetaBaseChange.grp_generic U.toUnifPre) (TFK (R := R) F) _ rfl
end GlobalTheory.Poinc.Eq8.TorMatchLaws
