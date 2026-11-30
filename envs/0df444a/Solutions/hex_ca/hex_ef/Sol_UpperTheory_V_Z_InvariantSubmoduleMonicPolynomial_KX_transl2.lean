-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.transl2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:38:04.637498+00:00
-- url     : https://prove2.me/submissions/4b44a4df-47a6-48f9-ae5d-66f28b5e6828

import Definitions.hex_1c.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_ZeroLine
import Definitions.hex_6d.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_AbsMain
import Theorems.hex_17.hex_01.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_KX_transl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (Γ : Subgroup G) [Countable Γ] (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {D : Set G}
    (hF : IsFundamentalDomain Γ D μ) [IsFiniteMeasure (μ.restrict D)] (h : G × G → ℂ) (hc : Continuous h) (B : ℝ)
    (hB : ∀ m, ‖h m‖ ≤ B) (hh : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, ∀ a b, h (γ₁ * a, γ₂ * b) = h (a, b)) (x : G × G) :
    ∫ m, h (m * x) ∂(μ.restrict D).prod (μ.restrict D) = ∫ m, h m ∂(μ.restrict D).prod (μ.restrict D) := by
  rw [integral_prod (fun m => h (m * x))
      (Integrable.of_bound (hc.comp (continuous_mul_const x)).aestronglyMeasurable B (ae_of_all _ fun _ => hB _)),
    integral_prod _ (Integrable.of_bound hc.aestronglyMeasurable B (ae_of_all _ fun _ => hB _)),
    ← transl Γ μ hF (fun a => ∫ b in D, h (a, b) ∂μ) (fun γ hγ a => by
      simpa only [one_mul] using congrArg (fun f => ∫ b in D, f b ∂μ) (funext fun b => hh γ hγ 1 (one_mem _) a b)) x.1]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  exact transl Γ μ hF (fun b => h (a * x.1, b)) (fun γ hγ b => by simpa only [one_mul] using hh 1 (one_mem _) γ hγ (a * x.1) b) x.2
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
