-- Prove2me | Theorems.hex_2a.hex_9e.Thm_UpperTheory_thetaSeries_ratSL2_mul_invariant
-- name    : UpperTheory.thetaSeries_ratSL2_mul_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:02:11.015004+00:00
-- url     : https://prove2.me/theorems/2a9e6613-25d1-577f-acd3-af23394bb52c
-- title:
--   Upper Theory: theta Series rat SL2 mul invariant
-- statement:
--   The Upper Theory construction uses the theta Series rat SL2 mul invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ThetaSeriesRatSL2MulInvariant.lean#L38-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ThetaSeriesRatSL2MulInvariant.lean#L38-L51

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_a2.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_BddInt
import Definitions.hex_3c.hex_14.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_KkCpt
import Definitions.hex_14.hex_85.Def_Development_AutomorphicArithmetic_WhittakerHecke_ThetaSeriesRatSL2MulInvariant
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)

theorem UpperTheory.thetaSeries_ratSL2_mul_invariant :
    ∀ (Φ : (Fin 2 → A ℚ) → ℂ) (t : ℝ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℚ) (g : G1 ℚ) (h : GL (Fin 2) (A ℚ)),
        ThR Φ t (gl (ratS ℚ γ * g) * h) = ThR Φ t (gl g * h) := by sorry
