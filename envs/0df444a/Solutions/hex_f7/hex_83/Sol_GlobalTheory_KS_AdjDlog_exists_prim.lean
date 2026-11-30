-- Prove2me | solution 1 for GlobalTheory.KS.AdjDlog.exists_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:06:01.878851+00:00
-- url     : https://prove2.me/submissions/3756c6e3-d750-441e-9e2f-936950bfc1bd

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
import Theorems.hex_30.hex_20.Thm_GlobalTheory_KS_AdjDlog_app_eq_pbT
import Theorems.hex_3e.hex_9d.Thm_GlobalTheory_KS_AdjDlog_val_res
import Theorems.hex_71.hex_2b.Thm_GlobalTheory_KS_AdjDlog_alg_unit
import Theorems.hex_f9.hex_df.Thm_GlobalTheory_KS_AdjDlog_alg_dlog
import Theorems.hex_ba.hex_e3.Thm_GlobalTheory_KS_AdjDlog_eF_sq
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_f2.hex_83.Thm_GlobalTheory_KS_pbT_rsT
import Theorems.hex_39.hex_eb.Thm_GlobalTheory_KS_rsT_add
import Theorems.hex_bb.hex_4d.Thm_GlobalTheory_KS_rsT_constFn
import Theorems.hex_fd.hex_bd.Thm_GlobalTheory_KS_rsT_mul
import Theorems.hex_40.hex_71.Thm_GlobalTheory_KS_rsT_of_le
import Theorems.hex_7c.hex_d6.Thm_GlobalTheory_KS_rsT_pbT
import Theorems.hex_e9.hex_04.Thm_GlobalTheory_KS_rsT_rsT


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
variable {K : Type} [Field K] (A : Over (Sp K))
namespace GlobalTheory.KS.AdjDlog
theorem _root_.solution {I : Type} (U U' : I → A.left.Opens)
    (W : ∀ i k, Γ((epsR K ⊗ A).left, (snd (epsR K) A).left ⁻¹ᵁ U i ⊓ (snd (epsR K) A).left ⁻¹ᵁ U' k)ˣ) :
    ∃ β : ∀ i k, Γ(A.left, U i ⊓ U' k), ∀ i k i' k' (O : A.left.Opens), O ≤ U i ⊓ U' k → O ≤ U i' ⊓ U' k' →
      ∀ G c H φ : Γ(A.left, O), IsUnit G → IsUnit H →
      rsT (W i k).val ((snd (epsR K) A).left ⁻¹ᵁ O) * ((snd (epsR K) A).left.app O).hom G *
          (((snd (epsR K) A).left.app O).hom H + eF A _ * ((snd (epsR K) A).left.app O).hom (H * φ)) =
        (((snd (epsR K) A).left.app O).hom G + eF A _ * ((snd (epsR K) A).left.app O).hom (G * c)) *
          ((snd (epsR K) A).left.app O).hom H * rsT (W i' k').val ((snd (epsR K) A).left ⁻¹ᵁ O) →
      rsT (β i k) O + φ = c + rsT (β i' k') O := by
  have inj : ∀ (O : A.left.Opens) a b a' b',
      ((snd (epsR K) A).left.app O).hom a + eF A _ * ((snd (epsR K) A).left.app O).hom b =
      ((snd (epsR K) A).left.app O).hom a' + eF A _ * ((snd (epsR K) A).left.app O).hom b' → a = a' ∧ b = b' :=
    fun O a b a' b' h => Prod.ext_iff.1 (((thick A).2 O _).unique (y₁ := (a, b)) (y₂ := (a', b')) rfl h)
  have le : ∀ i k, (snd (epsR K) A).left ⁻¹ᵁ (U i ⊓ U' k) ≤
      (snd (epsR K) A).left ⁻¹ᵁ U i ⊓ (snd (epsR K) A).left ⁻¹ᵁ U' k := fun i k =>
    le_inf ((snd (epsR K) A).left.preimage_mono inf_le_left) ((snd (epsR K) A).left.preimage_mono inf_le_right)
  choose a β ha hab using fun i k => alg_unit ((snd (epsR K) A).left.app (U i ⊓ U' k)).hom (eF A _) (eF_sq A _)
    (inj _) (fun F => by obtain ⟨ab, h, -⟩ := (thick A).2 _ F; exact ⟨ab.1, ab.2, h⟩)
    (res (le i k) (W i k)).val (Units.isUnit _)
  have key : ∀ i k (O : A.left.Opens), O ≤ U i ⊓ U' k → rsT (W i k).val ((snd (epsR K) A).left ⁻¹ᵁ O) =
      ((snd (epsR K) A).left.app O).hom (rsT (a i k) O) +
        eF A _ * ((snd (epsR K) A).left.app O).hom (rsT (a i k) O * rsT (β i k) O) := by
    intro i k O hO
    have l := (snd (epsR K) A).left.preimage_mono hO
    have e := congrArg (rsT · ((snd (epsR K) A).left ⁻¹ᵁ O)) (hab i k)
    simp only [rsT_add, rsT_mul] at e
    rw [val_res, rsT_rsT (le i k) l, app_eq_pbT, app_eq_pbT, rsT_pbT _ le_rfl l, rsT_pbT _ le_rfl l,
      rsT_constFn (R := DualNumber K) _ l] at e
    rw [e, ← rsT_mul, app_eq_pbT, app_eq_pbT, pbT_rsT _ hO le_rfl, pbT_rsT _ hO le_rfl]
  refine ⟨β, fun i k i' k' O hO hO' G c H φ hG hH h => ?_⟩
  rw [key i k O hO, key i' k' O hO'] at h
  refine alg_dlog _ _ (eF_sq A _) (inj O) ?_ hG hH h
  rw [rsT_of_le hO]
  exact (ha i k).map _
end GlobalTheory.KS.AdjDlog
