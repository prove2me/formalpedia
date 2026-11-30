-- Prove2me | solution 1 for GlobalTheory.Mem.Lift.OscBound.hasDerivAt_osc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:01:14.292128+00:00
-- url     : https://prove2.me/submissions/d16c9681-ff3e-4edf-b4ab-9c733adbefb5

import Mathlib
import Definitions.hex_47.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsQuadOfPlane
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitian
import Definitions.hex_c8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionOfGaussianPairings
import Definitions.hex_37.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSet
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_ec.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtOscillatorIntegralSymplecticPathStatement
import Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOscillatorActionUnitaryPolynomialBound
import Theorems.hex_58.hex_a6.Thm_GlobalTheory_Mem_Lift_OscBound_osc_eq
import Theorems.hex_04.hex_2d.Thm_GlobalTheory_RealWeil_Osc_osc_one
import Theorems.hex_8a.hex_d5.Thm_GlobalTheory_T_hasDerivAt_oscillatorIntegral_symplecticPath


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift
open scoped RealInnerProductSpace ContDiff Real ComplexOrder Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Lift GlobalTheory.Mem.Lift.OscBound
open GlobalTheory.RealWeil.Osc GlobalTheory.RealWeil.UnitaryOsc
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] {J : V ≃ₗᵢ[ℝ] V}
  {ρ : V → B →L[ℂ] B} {G : Type} [Group G] {k : G →* (V →L[ℝ] V)} {c : G → ℂ}
namespace GlobalTheory.Mem.Lift.OscBound
theorem _root_.solution (hJ : ∀ x, J (J x) = -x) (h : IsHeis (omJ J) ρ)
    (hk : ∀ g x y, omJ J (k g x) (k g y) = omJ J x y) (hc : c 1 = 1) (γ : ℝ → G) (hγ : γ 0 = 1) (X : V →L[ℝ] V)
    (hX : HasDerivAt (fun t => k (γ t)) X 0) (hcγ : DifferentiableAt ℝ (fun t => c (γ t)) 0)
    {κ : Type} [Fintype κ] (a : κ → ℂ) (p q : κ → V) (hq : IsQuadOf (omJ J) X a p q) :
    ∃ lam : ℂ, ∀ f, Sm ρ f → HasDerivAt (fun t => osc h hk c (γ t) f) (quad ρ a p q f + lam • f) 0 := by
  obtain ⟨l, hl⟩ := GlobalTheory.T.hasDerivAt_oscillatorIntegral_symplecticPath V B J ρ hJ h (fun t => k (γ t)) X (by simp only [hγ, map_one]) hX
    (fun t => hk (γ t)) κ a p q hq
  refine ⟨l + deriv (fun t => c (γ t)) 0, fun f hf => ?_⟩
  have h1 := hcγ.hasDerivAt.fun_smul (hl f hf)
  have h2 := osc_one hJ h hk hc hf
  rw [osc_eq, hc, one_smul] at h2
  simp only [hγ, hc, one_smul, h2] at h1
  simp only [osc_eq]
  rw [add_smul, ← add_assoc]
  exact h1
end GlobalTheory.Mem.Lift.OscBound
