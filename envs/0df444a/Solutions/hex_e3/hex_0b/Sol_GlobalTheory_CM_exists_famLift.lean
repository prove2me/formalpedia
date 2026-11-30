-- Prove2me | solution 1 for GlobalTheory.CM.exists_famLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:15:38.709454+00:00
-- url     : https://prove2.me/submissions/f60fcceb-56fe-4122-a8b3-f4c58c4bf733

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_07.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoCubeLBMulRightOf
import Definitions.hex_9a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TensorPairingIdentityOfPureTensorsStatement
import Definitions.hex_fb.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTensorProductHomOfCmCurveHomFamily
import Theorems.hex_e8.hex_da.Thm_GlobalTheory_CM_IsKForm_map_eq
import Theorems.hex_7e.hex_ff.Thm_GlobalTheory_LamCalc_cubeLB_isLB
import Theorems.hex_7b.hex_98.Thm_GlobalTheory_T_tensor_pairing_identity_of_pure_tensors
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM
namespace GlobalTheory.CM
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] (ω : R) (C : Ell H R ω) (D₁ D : Datum H) (ε : ℤˣ) (h₁ : D₁.La → D₁.La → OK H) (h : D.La → D.La → OK H) (T₁ T : PAT H (Sp R)) (t : IsTen C D₁ h₁ T₁) (L : Submodule (𝓞 E) D.La) (ψ : L → (C.P.A ⟶ T.t.G)) (f : D₁.La →ₗ[𝓞 E] L) (c : 𝓞 E), IsKForm D₁ ε h₁ → IsKForm D ε h → (∀ a b, D.EF (f a) (f b) = D₁.EF (c • a) b) → IsFam C T h L ψ →
  ∃ Φ : T₁.t.G ⟶ T.t.G, Serre.IsLinearHom T₁.t.act T.t.act Φ ∧ (∀ a, t.ten.tmul a ≫ Φ = ψ (f a)) ∧ LamEq T.t.PP.L Φ Φ T₁.t.PP.L (T₁.t.act.act c) (𝟙 T₁.t.G) := by
  intro E _ _ _ H R _ ω C D₁ D ε h₁ h T₁ T t L ψ f c k₁ k hf ⟨l, hadd, hsmul, hlam⟩
  let F : D₁.La →ₗ[OK H] Serre.Pts (Serre.comapAct T.t.act (algebraMap (OK H) (𝓞 E))) C.P.A :=
    { toFun := fun a => Serre.Pts.mk _ (ψ (f a))
      map_add' := fun a b => Serre.Pts.ext (by rw [map_add]; exact hadd _ _)
      map_smul' := fun s a => Serre.Pts.ext (by
        have e : f (s • a) = (s : 𝓞 E) • f a := f.map_smul (s : 𝓞 E) a
        rw [e]; exact hsmul _ _) }
  have hF : ∀ a, Serre.IsLinearHom C.act (Serre.comapAct T.t.act (algebraMap (OK H) (𝓞 E))) (F a).hom :=
    fun a => l (f a)
  have hm : IsMonHom (t.ten.lift F hF) := (t.ten.isLinearHom_lift F hF).isMonHom
  have ht : ∀ a, t.ten.tmul a ≫ t.ten.lift F hF = ψ (f a) := fun a => t.ten.tmul_lift F hF a
  refine ⟨t.ten.lift F hF, ⟨hm, fun s => ?_⟩, ht, ?_⟩
  · have := T₁.t.act.hom s
    have := T.t.act.hom s
    refine t.ten.hom_ext fun a => ?_
    rw [← Category.assoc, ← t.lin, ht, ← Category.assoc, ht, map_smul, hsmul]
  · refine GlobalTheory.T.tensor_pairing_identity_of_pure_tensors _ _ _ _ _ _ _ t.ten _ _ _ t.ten _ _ _ _ _ _ _ _ T.t.PP.isLB T₁.t.PP.isLB
      ⟨T.t.cub.t, T.t.cub.isGen⟩ ⟨T₁.t.cub.t, T₁.t.cub.isGen⟩ hm hm (T₁.t.act.hom c) inferInstance fun a b => ?_
    rw [ht, ht, ← t.lin, Category.comp_id]
    have e := hlam (f a) (f b)
    rw [k₁.map_eq k f c hf] at e
    exact LBIso.trans (LamCalc.cubeLB_isLB T.t.PP.isLB _) (LamCalc.cubeLB_isLB C.P.isLB _)
      (LamCalc.cubeLB_isLB T₁.t.PP.isLB _) e (LBIso.symm (t.lam (c • a) b))
end GlobalTheory.CM
