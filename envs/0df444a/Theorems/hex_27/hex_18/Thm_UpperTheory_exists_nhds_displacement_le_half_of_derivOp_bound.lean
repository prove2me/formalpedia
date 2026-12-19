-- Prove2me | Theorems.hex_27.hex_18.Thm_UpperTheory_exists_nhds_displacement_le_half_of_derivOp_bound
-- name    : UpperTheory.exists_nhds_displacement_le_half_of_derivOp_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:43:48.139728+00:00
-- url     : https://prove2.me/theorems/27180b47-b9e1-5904-bb26-642dfa6f0e7f
-- title:
--   Upper Theory: exists nhds displacement le half of deriv Op bound
-- statement:
--   The Upper Theory construction uses the exists nhds displacement le half of deriv Op bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ExistsNhdsDisplacementLeHalfOfDerivOpBound.lean#L7-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ExistsNhdsDisplacementLeHalfOfDerivOpBound.lean#L7-L62

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_e4.hex_8e.Def_Development_AutomorphicArithmetic_TwistedTraces_NormExpSmulSubLeNormDerivOp
import Definitions.hex_74.hex_d5.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsNhdsDisplacementLeHalfOfDerivOpBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C Polynomial Topology

theorem UpperTheory.exists_nhds_displacement_le_half_of_derivOp_bound :
    ∀ (𝔸 : Type) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] (G : Subgroup 𝔸ˣ) (𝔤 : Submodule ℝ 𝔸) (h : IsExpLieAlgebra G 𝔤) (d : ℕ) (b : Module.Basis (Fin d) ℝ h.lieSubalgebra) (C : ℝ), ∃ N ∈ 𝓝 (1 : G), ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E) (v : E), (∀ g w, ‖π g w‖ = ‖w‖) → h.IsSmoothVector π v → (∀ i, ‖h.derivOp π (h.ofLie (b i)) v‖ ≤ C * ‖v‖) → ∀ a ∈ N, ‖π a v - v‖ ≤ 1 / 2 * ‖v‖ := by sorry
