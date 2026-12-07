-- Prove2me | Theorems.hex_3e.hex_7e.Thm_UpperTheory_ConvolutionTheory_R2_datAlg
-- name    : UpperTheory.ConvolutionTheory.R2.datAlg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:17.524342+00:00
-- url     : https://prove2.me/theorems/3e7ea256-253d-556f-9553-7d5b11aee2fd
-- title:
--   R2: dat Alg
-- statement:
--   The R2 construction uses the dat Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/DatAlg.lean#L8-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/DatAlg.lean#L8-L89

import Definitions.hex_ac.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaLiftTrivialOrbitTermsVanish
import Definitions.hex_94.hex_56.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_DatAlg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Classical
open UpperTheory.ConvolutionTheory.R2

theorem UpperTheory.ConvolutionTheory.R2.datAlg :
    ∀ (F E : Type) [Field F] [CharZero F] [Field E] [Algebra F E], Module.finrank F E = 2 →
      ∃ (δ : F) (θ : E) (σ : E ≃ₐ[F] E) (b : Module.Basis (Fin 2) F E), b 0 = 1 ∧ b 1 = θ ∧ θ ^ 2 = algebraMap F E δ ∧ σ θ = -θ := by sorry
