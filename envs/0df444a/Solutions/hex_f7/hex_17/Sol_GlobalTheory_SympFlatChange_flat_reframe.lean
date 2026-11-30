-- Prove2me | solution 1 for GlobalTheory.SympFlatChange.flat_reframe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:04:59.118253+00:00
-- url     : https://prove2.me/submissions/f594a54c-331b-42f7-a0d6-5722c688d4c7

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_38.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransformStatement
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackForm
import Theorems.hex_78.hex_25.Thm_GlobalTheory_SympFlatChange_flat_reframe_pt
import Theorems.hex_81.hex_e0.Thm_GlobalTheory_SympFlatChange_flat_diffAt
import Theorems.hex_90.hex_75.Thm_GlobalTheory_SympFlatChange_riem_vecMul_symp
import Theorems.hex_10.hex_c2.Thm_GlobalTheory_T_period_map_symplectic_transform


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
open GlobalTheory GlobalTheory.SympFlatChange
namespace GlobalTheory.SympFlatChange
theorem _root_.solution {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap B τ) (γ : Sp g) (P : Pt E g) (hP : P ∈ cov B g) :
    flat (fun b => moeb γ (τ b)) (reframe τ γ P) = flat τ P ᵥ* (γ⁻¹).mat ∧
      pull (reframe τ γ) (om0 fun b => moeb γ (τ b)) P = om0 τ P := by
  obtain ⟨hτ', hY, hR⟩ := GlobalTheory.T.period_map_symplectic_transform hτ γ
  have hopen : IsOpen (cov B g) := hτ.1.prod isOpen_univ
  have hpt : ∀ Q ∈ cov B g, flat (fun b => moeb γ (τ b)) (reframe τ γ Q) =
      flat τ Q ᵥ* (γ⁻¹).mat := fun Q hQ =>
    flat_reframe_pt γ Q (hτ.2.2 _ hQ.1) (hτ'.2.2 _ hQ.1) (hY _ hQ.1)
  refine ⟨hpt P hP, ?_⟩
  have hRP : reframe τ γ P ∈ cov B g := ⟨hP.1, trivial⟩
  have hF := flat_diffAt hτ' hRP
  have hRd : DifferentiableAt ℝ (reframe τ γ) P :=
    ((hR P hP).differentiableAt (hopen.mem_nhds hP)).restrictScalars ℝ
  have hG := flat_diffAt hτ hP
  let L : Fl g →L[ℝ] Fl g := LinearMap.toContinuousLinearMap (Matrix.vecMulLinear (γ⁻¹).mat)
  have hL : HasFDerivAt (fun Q => flat τ Q ᵥ* (γ⁻¹).mat) (L.comp (fderiv ℝ (flat τ) P)) P :=
    L.hasFDerivAt.comp P hG.hasFDerivAt
  have heq : (flat (fun b => moeb γ (τ b)) ∘ reframe τ γ) =ᶠ[nhds P]
      fun Q => flat τ Q ᵥ* (γ⁻¹).mat :=
    Filter.eventually_of_mem (hopen.mem_nhds hP) fun Q hQ => hpt Q hQ
  have hd : (dflat (fun b => moeb γ (τ b)) (reframe τ γ P)).comp (fderiv ℝ (reframe τ γ) P) =
      L.comp (dflat τ P) := by
    rw [dflat, dflat, ← fderiv_comp P hF hRd, heq.fderiv_eq, hL.fderiv]
  ext v
  have h0 := congrArg (fun f => f (v 0)) hd
  have h1 := congrArg (fun f => f (v 1)) hd
  simp only [ContinuousLinearMap.comp_apply] at h0 h1
  show riem (dflat _ (reframe τ γ P) (fderiv ℝ (reframe τ γ) P (v 0)))
      (dflat _ (reframe τ γ P) (fderiv ℝ (reframe τ γ) P (v 1))) = riem (dflat τ P (v 0)) (dflat τ P (v 1))
  rw [h0, h1]
  exact riem_vecMul_symp γ⁻¹ _ _
end GlobalTheory.SympFlatChange
