-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementKFinC.translates_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:55:19.11537+00:00
-- url     : https://prove2.me/submissions/e2fd3f0b-e9a4-4ab8-9395-a4c0f4858e60

import Mathlib
import Definitions.hex_a0.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_TemperedDerivatives_StepsD
import Definitions.hex_05.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzStable
import Definitions.hex_d8.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeKFixed
import Theorems.hex_9b.hex_36.Thm_GlobalTheory_CompanionTheory_GodementKFinC_norm_det_eq_one
import Theorems.hex_ee.hex_1e.Thm_GlobalTheory_CompanionTheory_GodementKFinC_sec_translate
import Theorems.hex_14.hex_26.Thm_GlobalTheory_CompanionTheory_GodementKFinC_gauK_translate_mem
import Theorems.hex_76.hex_85.Thm_GlobalTheory_CompanionTheory_GodementSectionC_exists_rightTranslate
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_e7.hex_fe.Thm_GroundTheory_Global_IdeleClassLimit_of_injective
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_bb.hex_8d.Thm_GroundTheory_LocalField_finiteDimensional_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Ad3.K Ad3.K.LC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementKFinC
open GlobalTheory.CompanionTheory.GodementSectionC
namespace GlobalTheory.CompanionTheory.GodementKFinC
theorem _root_.solution : DKfd := by
  intro hS k hk Ψ hΨ
  let L : Sw →ₗ[ℂ] (GL (Fin 3) ℂ → ℂ) :=
    { toFun := sec k
      map_add' := fun A B => (hS k hk A B 0).1
      map_smul' := fun c A => (hS k hk A 0 c).2 }
  let co : Sw →ₗ[ℂ] (M23 × (Fin 2 → ℂ) → ℂ) :=
    { toFun := fun f => f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hco : Function.Injective co := fun A B h => SchwartzMap.ext (congrFun h)
  let F : Submodule ℂ Sw := (spP (2 * k - 2) (4 * k - 4)).comap co
  let e : F →ₗ[ℂ] spP (2 * k - 2) (4 * k - 4) := co.restrict (fun _ hx => hx)
  have he : Function.Injective e := fun A B h =>
    Subtype.ext (hco (congrArg Subtype.val h))
  haveI : FiniteDimensional ℂ F := FiniteDimensional.of_injective e he
  have hle : Submodule.span ℂ {W' | ∃ o ∈ U3, W' = fun g => sec k Ψ (g * o)} ≤ F.map L := by
    refine Submodule.span_le.2 ?_
    rintro W ⟨o, ho, rfl⟩
    obtain ⟨Ψ₀, hΨ₀⟩ := exists_rightTranslate o Ψ
    refine ⟨Ψ₀, ?_, funext fun g => ?_⟩
    · have hf : co Ψ₀ = fun p : M23 × (Fin 2 → ℂ) =>
          gauK k (Matrix.of.symm (Matrix.of p.1 * (o : Matrix (Fin 3) (Fin 3) ℂ)), p.2) := by
        funext p
        change Ψ₀ (p.1, p.2) = _
        rw [hΨ₀, hΨ]
      change co Ψ₀ ∈ spP (2 * k - 2) (4 * k - 4)
      rw [hf]
      exact gauK_translate_mem k _ ho
    · exact (sec_translate k Ψ Ψ₀ g o (norm_det_eq_one _ ho) hΨ₀).symm
  exact Submodule.finiteDimensional_of_le hle
end GlobalTheory.CompanionTheory.GodementKFinC
