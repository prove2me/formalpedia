-- Prove2me | solution 1 for GlobalTheory.UU.Transl.wv_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:01:40.366875+00:00
-- url     : https://prove2.me/submissions/5a745a09-1c94-46d6-98d2-a90e43200eb0

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordAdd
import Definitions.hex_2e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniquePullB
import Definitions.hex_5b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpFLinear
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitLevels
import Definitions.hex_9d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGrpActIterateEqOfPowEqOne
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenOfIso
import Definitions.hex_9d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLevelPoint
import Definitions.hex_68.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfWeightSum
import Definitions.hex_f1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombBijective
import Definitions.hex_5c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FourierJacobiExpansionOverFieldInjective
import Definitions.hex_ec.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionTranslationActsOnExpansions
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.Transl
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  {U : PreU I D A G} {S : Type} [CommRing S] {φ : R →+* S} [IsLocalRing S]
open ReciprocityTheory.ChartRestriction.G.DVR FormalPoint
omit [IsLocalRing S]
namespace GlobalTheory.UU.Transl
theorem _root_.solution (e : ℕ) {Z : Scheme.{0}} {z : Z} {JG J} (hJG : Good U.P.L.L z JG) (hJ : Good D.P.L z J)
    (a : Z ⟶ (thickObj R I e G).left) : wv U (e + 1) z JG J (a ≫ thickMap R I e G) = wv U e z JG J a := by
  have h₄ : thickMap R I e G ≫ (fstG I (e + 1) G).left = (fstG I e G).left :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  rw [wv, Category.assoc, Category.assoc, U.gt_q, h₄]
  exact U.w_compat e Z a z _ _ (hJ (a ≫ (U.gt e).pG.left)) (hJG (a ≫ (fstG I e G).left))
end GlobalTheory.UU.Transl
