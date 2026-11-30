-- Prove2me | Theorems.hex_29.hex_01.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_KX_absMain
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.absMain
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:29:47.437336+00:00
-- url     : https://prove2.me/theorems/290132cc-89f2-4183-b153-5e25d4e483fd
-- title:
--   KX: abs Main
-- statement:
--   The KX construction uses the abs Main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/HeightTwoBlocks/AbsMain.lean#L53-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/HeightTwoBlocks/AbsMain.lean#L53-L93

import Definitions.hex_1c.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_ZeroLine
import Definitions.hex_6d.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_AbsMain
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

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.absMain {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (ν : Measure M) [IsFiniteMeasure ν] (Kc U : Subgroup G) [CompactSpace Kc] [CompactSpace U]
    (hUK : U ≤ Kc) (κ : Measure Kc) [κ.IsHaarMeasure] (lam : Measure U) [IsProbabilityMeasure lam]
    (l : M → G) (hl : Continuous l) (a : ℝ → G) (ha : Continuous a) (F : M → ℂ) (hF : Continuous F) (W : G → ℂ) (hW : Continuous W)
    (hb : ∀ C : Set G, IsCompact C → ∃ B : ℝ, ∀ m, ∀ g ∈ C, ‖F m‖ * ‖W (l m * g)‖ ≤ B) (x : U → M) (hx : Continuous x)
    (key : ∀ (u : U) m t k, W (l m * (a t * k)) = W (l (m * x u) * (a t * ((u : G)⁻¹ * k))))
    (I : G → ℂ) (hI : ∀ g, I g = ∫ m, conj (F m) * W (l m * g) ∂ν) (hIc : Continuous I)
    (htr : ∀ g y, ∫ m, conj (F (m * y)) * W (l (m * y) * g) ∂ν = I g) (t₀ : ℝ) (f : G → ℂ)
    (hv : ∀ m (k : Kc), f (l m * k) = ∫ u : U, F (m * x u) * I (a t₀ * ((u : G)⁻¹ * k)) ∂lam)
    (h0 : ∀ β : ℝ → ℂ, Continuous β → HasCompactSupport β →
      ∫ t, ∫ k : Kc, ∫ m, conj (β t * Complex.exp ((2 * t : ℝ) : ℂ) * f (l m * k)) * W (l m * (a t * k)) ∂ν ∂κ
        ∂(volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (Real.exp (-4 * t))) = 0) (k₀ : Kc) : I (a t₀ * k₀) = 0 := by sorry
