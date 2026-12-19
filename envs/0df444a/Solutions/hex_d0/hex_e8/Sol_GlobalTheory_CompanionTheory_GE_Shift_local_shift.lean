-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Shift.local_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:32:08.927628+00:00
-- url     : https://prove2.me/submissions/27c228f0-adda-44b5-8692-6d99104ea603

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_d7.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PushforwardIdealPowerShiftStatement
import Definitions.hex_41.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeOfAffineCoverStatement
import Definitions.hex_cf.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CokernelSectionIdealPowerStatement
import Definitions.hex_3f.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperPushforwardCoherentStatement
import Definitions.hex_76.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSectionsStatement
import Definitions.hex_ff.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSectionsStatement
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_78.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSectionsStatement
import Definitions.hex_3c.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperPullbackSystemQuasicoherent
import Theorems.hex_12.hex_b0.Thm_GlobalTheory_CompanionTheory_GE_Shift_exists_lift_pow_smul
import Theorems.hex_a4.hex_21.Thm_GlobalTheory_CompanionTheory_GE_Shift_mem_secs_adjKer
import Theorems.hex_52.hex_7e.Thm_GlobalTheory_CompanionTheory_GE_closedSys_pow
import Theorems.hex_31.hex_e8.Thm_GlobalTheory_T_cokernel_section_ideal_power
import Theorems.hex_2d.hex_53.Thm_GlobalTheory_T_ideal_power_subobject_sections
import Theorems.hex_b1.hex_e5.Thm_GlobalTheory_T_proper_pushforward_coherent
import Theorems.hex_a4.hex_8b.Thm_GlobalTheory_T_pushforward_ideal_power_shift
import Theorems.hex_4e.hex_0a.Thm_GlobalTheory_T_quasicoherent_sup_sections
import Theorems.hex_67.hex_d6.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_pushforward
import Theorems.hex_c3.hex_e3.Thm_GroundTheory_Arith_SchemeCoh_app_smul
import Theorems.hex_6b.hex_9c.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_cokernel
import Theorems.hex_2a.hex_50.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_pullback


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Shift
namespace GlobalTheory.CompanionTheory.GE.Shift
theorem _root_.solution {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X Z : Scheme.{0}}
    [X.Over (Spec (.of A))] [Z.Over (Spec (.of A))] [IsLocallyNoetherian X] (φ : Z ⟶ X)
    (hφ : IsProper φ) (hc : φ ≫ (X ↘ Spec (.of A)) = (Z ↘ Spec (.of A))) {E : X.Modules}
    (hE : IsCoherent E) (S : ℕ → Subobject E)
    (B : Subobject ((Scheme.Modules.pullback φ).obj E)) (hB : (B : Z.Modules).IsQuasicoherent)
    (hBS : ∀ e, B ⊔ powSub I _ (e + 1) = pullSys I φ E S e)
    (hK : (adjKer φ B : X.Modules).IsQuasicoherent)
    (V : X.Opens) (hV : IsAffineOpen V) :
    ∃ c : ℕ, ∀ e, secs (S (e + c)) V ⊆ secs (adjKer φ B ⊔ powSub I E (e + 1)) V := by
  haveI := hE.1
  have hG : IsCoherent (cokernel B.arrow) := isCoherent_cokernel B.arrow (isCoherent_pullback φ hE)
  have hP := GlobalTheory.T.proper_pushforward_coherent φ hφ hG
  obtain ⟨c₁, hc₁⟩ := GlobalTheory.T.pushforward_ideal_power_shift I φ hφ hc hG V hV
  haveI : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  haveI := hP.2 V hV
  let f : Γ(E, V) →ₗ[Γ(X, V)] Γ((Scheme.Modules.pushforward φ).obj (cokernel B.arrow), V) :=
    { toFun := (adjMap φ B).app V
      map_add' := map_add _
      map_smul' := Scheme.Modules.Hom.app_smul _ }
  let J : Ideal Γ(X, V) := Ideal.map (toFunctions (A := A) V) I
  have hJ : ∀ m, Ideal.map (toFunctions (A := A) V) (I ^ m) = J ^ m := fun m => Ideal.map_pow _ _ _
  obtain ⟨c₂, hc₂⟩ := exists_lift_pow_smul J f
  refine ⟨c₂ + c₁, fun e x hx => ?_⟩
  have h1 := GlobalTheory.T.cokernel_section_ideal_power I φ S B (e + (c₂ + c₁)) (hBS _) V x hx
  rw [show e + (c₂ + c₁) + 1 = (e + 1 + c₂) + c₁ by omega] at h1
  have h2 := hc₁ (e + 1 + c₂) _ h1
  rw [hJ] at h2
  obtain ⟨i, hi, hfi⟩ := hc₂ (e + 1) x h2
  have hker : x - i ∈ secs (adjKer φ B) V :=
    mem_secs_adjKer φ B V _ (by
      change f (x - i) = 0
      rw [map_sub, hfi, sub_self])
  have hpow : i ∈ secs (powSub I E (e + 1)) V := by
    rw [GlobalTheory.T.ideal_power_subobject_sections I E hE.1 (e + 1) V hV, hJ]
    exact hi
  have hsup := (GlobalTheory.T.quasicoherent_sup_sections hE.1 (adjKer φ B) (powSub I E (e + 1)) hK
    ((closedSys_pow I E).qcoh e)).2 V hV
  rw [hsup]
  exact ⟨x - i, hker, i, hpow, by abel⟩
end GlobalTheory.CompanionTheory.GE.Shift
