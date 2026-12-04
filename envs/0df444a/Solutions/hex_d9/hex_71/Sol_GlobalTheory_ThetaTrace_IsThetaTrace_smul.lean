-- Prove2me | solution 1 for GlobalTheory.ThetaTrace.IsThetaTrace.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:14:32.044908+00:00
-- url     : https://prove2.me/submissions/b791f8a4-e481-433f-a8bd-f895614b18ba

import Mathlib
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_d7.hex_0f.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsThRule
import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HkRelFrOfTransportIff
import Definitions.hex_ef.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtPull
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_b9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalSymLiftExistsUniqueGlobal
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_HeckeKerZero
import Definitions.hex_3e.hex_09.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsPointedOfIsHkIsog
import Theorems.hex_8e.hex_b0.Thm_GlobalTheory_ThetaTrace_isThetaTrace_iff
import Theorems.hex_7e.hex_c9.Thm_GlobalTheory_ThetaTrace_sv_smul
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_ThetaAct_sv_smul
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaTrace
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
variable (L : RigLB A) {Y : Scheme.{0}} {x x' : Y ⟶ S}
  (Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left) (k : ℤ)
variable {A L Ψ k}
variable {β : LB.Gen (isoLB A L Ψ k)} {s' : LB.Sec (LPow A L.L 1 (Over.mk x'))}
  {t t' : LB.Sec (LPow A L.L k (Over.mk x))} {U : ThetaGrp A L.L k (Over.mk x)}
namespace GlobalTheory.ThetaTrace
namespace IsThetaTrace
theorem _root_.solution {p : ℕ} {s u : LB.Sec (LPow A L.L 1 (Over.mk x))} {u' : LB.Sec (LPow A L.L 1 (Over.mk x'))}
    (h : IsThetaTrace A L Ψ p s s') (a : Γ(Y, ⊤))
    (hu : ∀ j, u.f j = liftFun A (T := Over.mk x) _ a * s.f j)
    (hu' : ∀ j, u'.f j = liftFun A (T := Over.mk x') _ a * s'.f j) : IsThetaTrace A L Ψ p u u' := by
  obtain ⟨β, s₁, n, c, hβ, ⟨α₀, α, g₀, n₀, cα, tw⟩, hr, hv⟩ := isThetaTrace_iff.1 h
  let u₁ : LB.Sec (LPow A L.L ((p : ℤ) ^ 2) (Over.mk x)) :=
    SecM.toSec A ((show Γ((Over.mk x).left, ⊤) from a) • SecM.ofSec A s₁)
  have h₁ : ∀ j, u₁.f j = liftFun A (T := Over.mk x) _ a * s₁.f j := fun _ => rfl
  refine isThetaTrace_iff.2 ⟨β, u₁, n, c, hβ, ⟨α₀, α, g₀, n₀, cα, fun j => fn_ext fun z hz => ?_⟩, hr,
    fun Z r z J hJ => ?_⟩
  · have e := congrArg (gs (𝟙 _) z _) (tw j)
    have hz' : (𝟙 (Over.mk x ⊗ A).left : _ ⟶ _) z ∈
      LB.wchart L.L ![(snd (Over.mk x) A).left, (snd (Over.mk x) A ^ p).left] j := hz
    have l₀ := chart_le_zero A L.L (snd (Over.mk x) A ^ p) j
    have l₁ := chart_le_pull A L.L (mulT A (Over.mk x) p) (snd (Over.mk x) A ^ p) (lift_snd _ _) j
    have a₀ := fun w => gs_res (𝟙 _) z l₀ hz' w
    have a₁ := fun w => (gs_res (𝟙 _) z l₁ hz' (((mulT A (Over.mk x) p).left.app _).hom w)).trans
      (gs_pull (𝟙 _) (mulT A (Over.mk x) p).left z
        (LB.wchart L.L (fun _ : Fin 1 => (snd (Over.mk x) A).left) fun _ => j 1) (l₁ hz') w)
    have b₀ : gs (𝟙 _) z _ (u₁.f fun _ => j 0) = gs (𝟙 _ ≫ (fst (Over.mk x) A).left) z ⊤ a * _ :=
      (gs_mul (𝟙 _) z _ (l₀ hz') _ _).trans (congrArg₂ (· * ·)
        ((gs_res _ z le_top (l₀ hz') _).trans (gs_pull _ (fst (Over.mk x) A).left z ⊤ trivial a)) rfl)
    have m₁ : (𝟙 _ ≫ (mulT A (Over.mk x) p).left) z ∈
      LB.wchart L.L (fun _ : Fin 1 => (snd (Over.mk x) A).left) fun _ => j 1 := l₁ hz'
    have b₁ : gs (𝟙 _ ≫ (mulT A (Over.mk x) p).left) z _ (u.f fun _ => j 1) =
        gs ((𝟙 _ ≫ (mulT A (Over.mk x) p).left) ≫ (fst (Over.mk x) A).left) z ⊤ a * _ :=
      (congrArg (gs _ z _) (hu _)).trans ((gs_mul _ z _ m₁ _ _).trans (congrArg₂ (· * ·)
        ((gs_res _ z le_top m₁ _).trans (gs_pull _ (fst (Over.mk x) A).left z ⊤ trivial a)) rfl))
    rw [Category.assoc, ← Over.comp_left, mulT, lift_fst] at b₁
    have e' := (a₀ _).symm.trans (e.trans ((gs_mul _ z _ hz' _ _).trans (congrArg₂ (· * ·) rfl (a₁ _))))
    refine (a₀ _).trans (b₀.trans (Eq.trans ?_ ((gs_mul _ z _ hz' _ _).trans
      (congrArg₂ (· * ·) rfl ((a₁ _).trans b₁))).symm))
    exact (congrArg (_ * ·) e').trans (mul_left_comm _ _ _)
  · rw [sv_smul (T := Over.mk x') hu' _ z hJ, hv _ r z J hJ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sv_smul (T := Over.mk x) h₁ _ z hJ, Category.assoc, Category.assoc, hβ.1.1, ← Over.comp_left, translT, lift_fst]
    exact mul_left_comm _ _ _
end IsThetaTrace
end GlobalTheory.ThetaTrace
