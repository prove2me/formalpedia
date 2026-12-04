-- Prove2me | solution 1 for GlobalTheory.Survey.SobolevContinuityLowGeneration.mult_equiv_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:35:22.673387+00:00
-- url     : https://prove2.me/submissions/54b65f6e-3aec-4019-9923-73cae4177688

import Mathlib
import Definitions.hex_47.hex_ef.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueInjectivityAt
import Definitions.hex_97.hex_25.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SobolevContinuityLowGeneration
import Theorems.hex_d1.hex_bc.Thm_GlobalTheory_Survey_SobolevContinuityLowGeneration_sobCont_zero
import Theorems.hex_35.hex_5b.Thm_GlobalTheory_Survey_SobolevContinuityLowGeneration_sobCont_smul
import Theorems.hex_0f.hex_fa.Thm_GlobalTheory_Survey_SobolevContinuityLowGeneration_sobCont_add
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.SobolevContinuityLowGeneration
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
open Classical
namespace GlobalTheory.Survey.SobolevContinuityLowGeneration
theorem _root_.solution {θ} {M : DSModel V S} {J χ} {U : MMap M} (hU : U ∈ Mult θ M J χ) :
    (∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ (v : M.Vec) (w : M.sm τ),
      (w : M.H τ) = M.rep τ g (v τ) → U (Function.update v τ w) = rTr V (atTau θ V τ g) (U v)) ∧
    ∀ τ (v : M.Vec) (x : GA D V), ∃ ℓ : M.H τ →ₗ[ℂ] ℂ, Sobolev₂ (lieAt V τ) (M.rep τ) ℓ ∧
      ∀ w : M.sm τ, ℓ w = U (Function.update v τ w) x := by
  induction hU using Submodule.span_induction with
  | mem T hT => exact ⟨hT.equiv, hT.cont⟩
  | zero => exact ⟨fun _ _ _ _ _ _ => rfl, fun τ v x => ⟨0, sobCont_zero _ _, fun _ => rfl⟩⟩
  | add T T' _ _ h h' =>
    refine ⟨fun τ g hg v w hw => ?_, fun τ v x => ?_⟩
    · rw [MultilinearMap.add_apply, h.1 τ g hg v w hw, h'.1 τ g hg v w hw]; rfl
    · obtain ⟨ℓ, a, b⟩ := h.2 τ v x
      obtain ⟨ℓ', a', b'⟩ := h'.2 τ v x
      exact ⟨ℓ + ℓ', sobCont_add a a', fun w => by rw [LinearMap.add_apply, b, b']; rfl⟩
  | smul c T _ h =>
    refine ⟨fun τ g hg v w hw => ?_, fun τ v x => ?_⟩
    · rw [MultilinearMap.smul_apply, h.1 τ g hg v w hw]; rfl
    · obtain ⟨ℓ, a, b⟩ := h.2 τ v x
      exact ⟨c • ℓ, sobCont_smul c a, fun w => by rw [LinearMap.smul_apply, b]; rfl⟩
end GlobalTheory.Survey.SobolevContinuityLowGeneration
