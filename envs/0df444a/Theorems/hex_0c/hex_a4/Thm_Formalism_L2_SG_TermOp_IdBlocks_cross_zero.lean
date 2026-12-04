-- Prove2me | Theorems.hex_0c.hex_a4.Thm_Formalism_L2_SG_TermOp_IdBlocks_cross_zero
-- name    : Formalism.L2.SG.TermOp.IdBlocks.cross_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:01:03.586152+00:00
-- url     : https://prove2.me/theorems/0ca4992c-1cae-50b0-ab47-159e3dcbefa7
-- title:
--   Id Blocks: cross zero
-- statement:
--   The Id Blocks construction uses the cross zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdBlocks.lean#L528-L601
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdBlocks.lean#L528-L601

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks
variable {G V V' : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [TopologicalSpace G]
  [OpensMeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V']

theorem Formalism.L2.SG.TermOp.IdBlocks.cross_zero (μG μN μH ν : Measure G) [SFinite μN] [IsFiniteMeasure μH]
    (S N H Γ Ω : Set G) (π : G → (V →L[ℂ] V)) (σ : G → (V' →L[ℂ] V')) (ψ : G → ℂ) (W : G → V) (W' : G → V')
    (hweil : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂μG = ∫⁻ x, (∫⁻ s, f (s * x) ∂((μN.prod μH).map (fun p => p.1 * p.2))) ∂ν)
    (hNS : N ⊆ S) (hHS : H ⊆ S) (hNH : ∀ n ∈ N, ∀ h ∈ H, n * h ∈ S)
    (hπm : ∀ a ∈ S, ∀ b ∈ S, π (a * b) = π a * π b) (hπN : ∀ n ∈ N, π n = 1)
    (hσm : ∀ a ∈ S, ∀ b ∈ S, σ (a * b) = σ a * σ b) (hσN : ∀ n ∈ N, σ n = 1)
    (hπu : ∀ g ∈ H, ∀ x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) (hσu : ∀ g ∈ H, ∀ x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hψ : ∀ s ∈ S, ‖ψ s‖ = 1)
    (hW : ∀ s ∈ S, ∀ x, W (s * x) = ψ s • π s (W x)) (hW' : ∀ s ∈ S, ∀ x, W' (s * x) = ψ s • σ s (W' x))
    (hWc : Continuous W) (hW'c : Continuous W')
    (hN : μN Nᶜ = 0) (hH : μH Hᶜ = 0) (hHi : ∀ g ∈ H, μH.map (fun x => g * x) = μH)
    (hπs : ∀ x, AEStronglyMeasurable (fun g => π g x) μH) (hσs : ∀ x, AEStronglyMeasurable (fun g => σ g x) μH)
    (hne : ∀ T : V' →ₗ[ℂ] V, (∀ h ∈ H, ∀ x, T (σ h x) = π h (T x)) → T = 0)
    (hc : Γ.Countable) (hmul : ∀ a ∈ Γ, ∀ b ∈ Γ, a * b ∈ Γ) (hinv : ∀ a ∈ Γ, a⁻¹ ∈ Γ)
    (hNi : ∀ a ∈ Γ, μN.map (fun x => a * x) = μN) (hΩ : IsFundL Γ Ω)
    (hint : IntegrableOn (fun x => (innerSL ℂ (W' x)).smulRight (W x)) Ω μG) :
    ∫ x in Ω, (innerSL ℂ (W' x)).smulRight (W x) ∂μG = 0 := by sorry
