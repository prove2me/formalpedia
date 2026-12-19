-- Prove2me | Theorems.hex_30.hex_91.Thm_UpperTheory_ab_le_mul_one_add_norm_of_finPart_mem_compact
-- name    : UpperTheory.ab_le_mul_one_add_norm_of_finPart_mem_compact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:14:27.196955+00:00
-- url     : https://prove2.me/theorems/3091e2d1-5f5a-546b-a94b-5db27f729e50
-- title:
--   Upper Theory: ab le mul one add norm of fin Part mem compact
-- statement:
--   The Upper Theory construction uses the ab le mul one add norm of fin Part mem compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnipotentInvariants/AbLeMulOneAddNormOfFinPartMemCompact.lean#L119-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnipotentInvariants/AbLeMulOneAddNormOfFinPartMemCompact.lean#L119-L180

import Definitions.hex_7f.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ThetaLiftEqAnisotropicPart
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_9a.hex_84.Def_GroundTheory_AutomorphicForms_ReductionIdele
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_88.hex_c7.Def_Development_AutomorphicArithmetic_UnipotentInvariants_AbLeMulOneAddNormOfFinPartMemCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical

theorem UpperTheory.ab_le_mul_one_add_norm_of_finPart_mem_compact :
    ∀ (K : Set (Fin 4 → FiniteAdeleRing (𝓞 ℚ) ℚ)) (δ : ℚ), IsCompact K → ∃ L : ℝ, 0 < L ∧ ∀ (a : (A ℚ)ˣ) (ξ : Fin 4 → ℚ), qr δ ξ ≠ 0 → finPartPi (sc a ξ) ∈ K → ab a ≤ L * (1 + ‖infPartPi (sc a ξ)‖) := by sorry
