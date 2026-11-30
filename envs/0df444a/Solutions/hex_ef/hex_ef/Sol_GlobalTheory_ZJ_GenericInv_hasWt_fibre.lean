-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericInv.hasWt_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:41:57.605187+00:00
-- url     : https://prove2.me/submissions/4524b95c-3583-400b-a722-5d9b1ac1dec3

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearMapEqZeroOfOneTmulMemRange
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_a4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericInvariantsGeneratedByRatios
import Theorems.hex_ce.hex_f3.Thm_GlobalTheory_ZJ_GenericInv_one_mem
import Theorems.hex_8e.hex_4c.Thm_GlobalTheory_ZJ_GenericInv_inK_push
import Theorems.hex_d4.hex_96.Thm_GlobalTheory_ZJ_GenericInv_inK_torus
import Theorems.hex_70.hex_38.Thm_GlobalTheory_GenericEq_appTop_scal
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_ec.hex_09.Thm_GlobalTheory_ZJ_SplitPull_appLE_app
import Theorems.hex_5f.hex_3d.Thm_GlobalTheory_ZJ_charUnit_zero_val
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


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
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericInv
open SplitPull
open scoped TensorProduct
namespace GlobalTheory.ZJ.GenericInv
theorem _root_.solution {R K : Type} [CommRing R] [Field K] {G : Over (Sp R)} [GrpObj G] (C : Charts G.left)
    (ψ : CommRingCat.of R ⟶ CommRingCat.of K) [IsAffineHom (pullback.fst G.hom (Spec.map ψ))]
    {a} (h₁ : ⊤ ≤ eSec G ⁻¹ᵁ C.W a) {V : G.left.Opens} {x : Γ(G.left, V)} {b : R} (hb : ψ.hom b ≠ 0)
    (H : ∀ (Y : Over (Sp R)) (k g : Y ⟶ G), C.InK a k → ∀ h h',
      Out.scal Y.hom b * (((k * g).left.appLE V ⊤ h').hom x - (g.left.appLE V ⊤ h).hom x) = 0)
    {d : ℕ} {c : Fin d → C.Cl} {i : splitTorus (Sp K) (Fin d → ℤ) ⟶ (Over.pullback (Spec.map ψ)).obj G}
    (hT : Charts.Torus (H := (Over.pullback (Spec.map ψ)).obj G) (C.pull (pullback.fst G.hom (Spec.map ψ))) c i) :
    HasWt i (pullback.fst G.hom (Spec.map ψ) ⁻¹ᵁ V) (((pullback.fst G.hom (Spec.map ψ)).app V).hom x) 0 := by
  intro Y t g h h'
  have hF := isGrpPullback_pullback G (Spec.map ψ)
  have e₁ : (1 : Over.mk (Y.hom ≫ Spec.map ψ) ⟶ G).left =
      (1 : Y ⟶ (Over.pullback (Spec.map ψ)).obj G).left ≫ pullback.fst G.hom (Spec.map ψ) :=
    (congrArg (fun z => z.left) (map_one (pushHom hF Y))).symm
  have o := one_mem h₁ (Over.mk (Y.hom ≫ Spec.map ψ))
  rw [e₁] at o
  have hk := (inK_push hF C a _).1 (inK_torus hT (a := a) o t)
  have hm := hF.2 Y (t ≫ i) g (pushPt hF.1.w (t ≫ i)) (pushPt hF.1.w g) rfl rfl
  have l : ⊤ ≤ (pushPt hF.1.w (t ≫ i) * pushPt hF.1.w g).left ⁻¹ᵁ V := by rw [hm]; exact h'
  have h0 := H _ _ (pushPt hF.1.w g) hk h l
  have hu : IsUnit (Out.scal (Y.hom ≫ Spec.map ψ) b) := by
    rw [← GenericEq.appTop_scal]
    refine IsUnit.map _ ?_
    have n := congrArg (fun k => k.hom b) (Scheme.ΓSpecIso_inv_naturality ψ)
    exact (show Out.scal (Spec.map ψ) b = _ from n.symm) ▸ hb.isUnit.map (Scheme.ΓSpecIso (.of K)).inv.hom
  rw [charUnit_zero_val, map_one, _root_.one_mul]
  exact (appLE_app _ _ _ hm V h' l x).trans <| (sub_eq_zero.1 (hu.mul_right_eq_zero.1 h0)).trans
    (appLE_app g.left _ (pushPt hF.1.w g).left rfl V h h x).symm
end GlobalTheory.ZJ.GenericInv
