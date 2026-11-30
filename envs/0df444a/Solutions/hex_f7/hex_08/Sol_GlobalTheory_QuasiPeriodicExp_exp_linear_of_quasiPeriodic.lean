-- Prove2me | solution 1 for GlobalTheory.QuasiPeriodicExp.exp_linear_of_quasiPeriodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:55:05.80248+00:00
-- url     : https://prove2.me/submissions/dcffb91e-7d70-424a-8a78-852e93db174e

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_48.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFundamentalDomainCovers
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Definitions.hex_80.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalForm
import Theorems.hex_2e.hex_9b.Thm_GlobalTheory_QuasiPeriodicExp_fibre_exp
import Theorems.hex_4f.hex_1e.Thm_GlobalTheory_ThetaMetSmooth_analyticOnNhd_of_differentiableOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.QuasiPeriodicExp
namespace GlobalTheory.QuasiPeriodicExp
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap U τ →
    ∀ (c : Fl g → E → ℂ) (ψ : Pt E g → ℂ), DifferentiableOn ℂ ψ (cov U g) →
    (∀ P ∈ cov U g, ψ P ≠ 0) → (∀ l ∈ stdLat g, ∀ P ∈ cov U g, ψ (transl τ l P) = c l P.1 * ψ P) →
    ∃ a : E → Fin g → ℂ, DifferentiableOn ℂ a U ∧
      ∀ P ∈ cov U g, ψ P = ψ (P.1, 0) * Complex.exp (a P.1 ⬝ᵥ P.2) := by
  intro g E _ _ _ U τ hτ c ψ hψ hψ0 hper
  have hcov : IsOpen (cov U g) := hτ.1.prod isOpen_univ
  have hmem : ∀ b ∈ U, ∀ z : Fin g → ℂ, ((b, z) : Pt E g) ∈ cov U g := fun b hb _ => ⟨hb, trivial⟩
  have hslice : ∀ b ∈ U, Differentiable ℂ (fun z : Fin g → ℂ => ψ (b, z)) := fun b hb z =>
    ((hψ (b, z) (hmem b hb z)).differentiableAt (hcov.mem_nhds (hmem b hb z))).comp z
      ((differentiableAt_const b).prodMk differentiableAt_id)
  have hpd : ∀ b ∈ U, ∀ v : Fin g → ℂ,
      fderiv ℂ (fun z : Fin g → ℂ => ψ (b, z)) 0 v = fderiv ℂ ψ (b, 0) (0, v) := by
    intro b hb v
    have h1 : HasFDerivAt ψ (fderiv ℂ ψ (b, 0)) (b, 0) :=
      ((hψ _ (hmem b hb 0)).differentiableAt (hcov.mem_nhds (hmem b hb 0))).hasFDerivAt
    have h2 : HasFDerivAt (fun z : Fin g → ℂ => ((b, z) : Pt E g))
        ((0 : (Fin g → ℂ) →L[ℂ] E).prod (ContinuousLinearMap.id ℂ _)) 0 :=
      (hasFDerivAt_const b 0).prodMk (hasFDerivAt_id 0)
    have h3 : HasFDerivAt (fun z : Fin g → ℂ => ψ (b, z))
        ((fderiv ℂ ψ (b, 0)).comp ((0 : (Fin g → ℂ) →L[ℂ] E).prod (ContinuousLinearMap.id ℂ _))) 0 :=
      h1.comp (0 : Fin g → ℂ) h2
    rw [h3.fderiv]
    simp
  refine ⟨fun b k => (ψ (b, 0))⁻¹ * fderiv ℂ ψ (b, 0) (0, Pi.single k 1), ?_, ?_⟩
  · have han := GlobalTheory.ThetaMetSmooth.analyticOnNhd_of_differentiableOn hcov hψ
    have hD : DifferentiableOn ℂ (fderiv ℂ ψ) (cov U g) := han.fderiv.differentiableOn
    have hinc : DifferentiableOn ℂ (fun b : E => ((b, 0) : Pt E g)) U :=
      (differentiable_id.prodMk (differentiable_const _)).differentiableOn
    have hmaps : Set.MapsTo (fun b : E => ((b, 0) : Pt E g)) U (cov U g) := fun b hb => hmem b hb 0
    refine differentiableOn_pi.2 fun k => ?_
    exact ((hψ.comp hinc hmaps).inv fun b hb => hψ0 _ (hmem b hb 0)).mul
      ((hD.comp hinc hmaps).clm_apply (differentiableOn_const _))
  · rintro ⟨b, z⟩ ⟨hb, -⟩
    have hA : ((τ b).map Complex.im).det ≠ 0 := (hτ.2.2 b hb).2.det_pos.ne'
    have key := fibre_exp hA (hslice b hb) (fun z => hψ0 _ (hmem b hb z))
      (fun l hl => ⟨c l b, fun z => hper l hl (b, z) (hmem b hb z)⟩) z
    simp only at key ⊢
    rw [key]
    congr 3
    funext k
    rw [hpd b hb]
end GlobalTheory.QuasiPeriodicExp
