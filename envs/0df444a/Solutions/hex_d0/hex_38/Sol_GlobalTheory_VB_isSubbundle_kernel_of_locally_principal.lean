-- Prove2me | solution 1 for GlobalTheory.VB.isSubbundle_kernel_of_locally_principal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:44:48.912394+00:00
-- url     : https://prove2.me/submissions/6d5c9863-331b-46e1-9b70-703bb7ebaebe

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentRefl
import Definitions.hex_92.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcDensEqOfGram
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_e9.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubbundleKernelOfLocallyPrincipal
import Theorems.hex_33.hex_e0.Thm_GlobalTheory_VB_isFrame_of_epi_mono_principal
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_VB_IsVB_isQuasicoherent
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_VB_Sub_isQuasicoherent
import Theorems.hex_1e.hex_1e.Thm_P2M_GlobalTheory_VB_isVB_X__of_shortExact_437e02946332
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM)
open GlobalTheory GlobalTheory.VB
namespace GlobalTheory.VB
theorem _root_.solution :
    ∀ (Y : Scheme.{0}) [IsIntegral Y] (E L : Y.Modules) (ψ : E ⟶ L) (n : ℕ), IsVB E (n + 1) →
      IsVB L 1 → (∀ y : Y, ∃ (V : Y.Opens) (l : Fin 1 → Γ(L, V)) (g : Γ(Y, V)) (t : Γ(E, V)),
        y ∈ V ∧ IsFrame l ∧ g ≠ 0 ∧ (ψ).app V t = g • l 0 ∧
        ∀ (W : Y.Opens) (h : W ≤ V) (s : Γ(E, W)), ∃ a : Γ(Y, W),
          (ψ).app W s = a • GlobalTheory.Twist.resM (L) h (g • l 0)) →
      IsSubbundle (Limits.kernel.ι ψ) ∧ IsVB (Limits.kernel ψ) n := by
  intro Y _ E L ψ n hE hL H
  have := hE.isQuasicoherent
  have := hL.isQuasicoherent
  have hM : IsVB (cokernel (kernel.ι ψ)) 1 := by
    intro y
    obtain ⟨V, l, g, t, hy, hl, hg, ht, hs⟩ := H y
    have e : cokernel.π (kernel.ι ψ) ≫ Abelian.factorThruCoimage ψ = ψ := Abelian.coimage.fac ψ
    exact ⟨V, _, hy, isFrame_of_epi_mono_principal (cokernel.π (kernel.ι ψ))
      (Abelian.factorThruCoimage ψ) hl hg (by rw [e]; exact ht) (by rw [e]; exact hs)⟩
  refine ⟨⟨inferInstance, 1, hM⟩, ?_⟩
  have hS : (ShortComplex.mk _ _ (cokernel.condition (kernel.ι ψ))).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  exact isVB_X₁_of_shortExact Y _ n 1 hS hE hM
end GlobalTheory.VB
