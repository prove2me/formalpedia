-- Prove2me | solution 1 for GlobalTheory.KS.AdjDlog.pbT_g_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:34:03.575884+00:00
-- url     : https://prove2.me/submissions/d9f779f7-c578-4cf8-aef5-1d40b8d85c6e

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_6b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsAlongGroupHom
import Definitions.hex_58.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningFieldStructure
import Definitions.hex_a9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueInvariantVectorFieldOfTangent
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_0d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CohomologyLogDerivativeAdjointEndomorphisms
import Theorems.hex_53.hex_eb.Thm_GlobalTheory_KS_AdjDlog_pbT_pbT
import Theorems.hex_30.hex_20.Thm_GlobalTheory_KS_AdjDlog_app_eq_pbT
import Theorems.hex_39.hex_4d.Thm_GlobalTheory_KS_AdjDlog_isUnit_pbT
import Theorems.hex_63.hex_89.Thm_GlobalTheory_KS_AdjDlog_transl_preimage
import Theorems.hex_27.hex_57.Thm_GlobalTheory_KS_AdjDlog_pbT_transl
import Theorems.hex_c0.hex_2e.Thm_GlobalTheory_KS_InvField_pbT_pbT
import Theorems.hex_69.hex_4f.Thm_GlobalTheory_KS_InvHom_pbT_pbT
import Theorems.hex_d4.hex_c0.Thm_GlobalTheory_KS_pbT_mul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.AdjDlog
variable {K : Type} [Field K] (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A]
omit [IsCommMonObj A]
namespace GlobalTheory.KS.AdjDlog
theorem _root_.solution {X : Scheme.{0}} (m : A.left ⟶ X) (L : LB X) {v : epsR K ⟶ A} (hv : IsTangent v) {dd}
    (hd : IsInvDer v dd) (f : A ⟶ A) (i i' : L.ι) (c : Γ(A.left, m ⁻¹ᵁ L.U i ⊓ m ⁻¹ᵁ L.U i'))
    (hc : pbT m (L.g i i').val (m ⁻¹ᵁ L.U i ⊓ m ⁻¹ᵁ L.U i') * c =
      dd _ (pbT m (L.g i i').val (m ⁻¹ᵁ L.U i ⊓ m ⁻¹ᵁ L.U i')))
    (O : A.left.Opens) (h : O ≤ f.left ⁻¹ᵁ (m ⁻¹ᵁ L.U i ⊓ m ⁻¹ᵁ L.U i')) :
    ∃ G : Γ(A.left, O), IsUnit G ∧
      pbT ((snd (epsR K) A ≫ f).left ≫ m) (L.g i i').val ((snd (epsR K) A).left ⁻¹ᵁ O) =
        ((snd (epsR K) A).left.app O).hom G ∧
      pbT (((fst (epsR K) A ≫ v) * (snd (epsR K) A ≫ f)).left ≫ m) (L.g i i').val ((snd (epsR K) A).left ⁻¹ᵁ O) =
        ((snd (epsR K) A).left.app O).hom G + eF A _ * ((snd (epsR K) A).left.app O).hom (G * pbT f.left c O) := by
  have l : m ⁻¹ᵁ L.U i ⊓ m ⁻¹ᵁ L.U i' ≤ m ⁻¹ᵁ (L.U i ⊓ L.U i') := fun _ hy => hy
  refine ⟨pbT f.left (pbT m (L.g i i').val (m ⁻¹ᵁ L.U i ⊓ m ⁻¹ᵁ L.U i')) O, ?_, ?_, ?_⟩
  · rw [pbT_pbT _ _ l h]
    exact isUnit_pbT (f.left ≫ m) (U := L.U i ⊓ L.U i') (h.trans (f.left.preimage_mono l)) _
  · rw [app_eq_pbT, pbT_pbT _ _ h le_rfl, pbT_pbT ((snd (epsR K) A).left ≫ f.left) m l ((snd (epsR K) A).left.preimage_mono h)]
    rfl
  · rw [← pbT_mul, hc, ← pbT_transl A hv hd f _ O h, pbT_pbT _ _ l]
    rw [transl_preimage A hv]
    exact (snd (epsR K) A).left.preimage_mono h
end GlobalTheory.KS.AdjDlog
