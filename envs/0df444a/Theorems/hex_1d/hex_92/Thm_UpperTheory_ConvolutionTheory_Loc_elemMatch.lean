-- Prove2me | Theorems.hex_1d.hex_92.Thm_UpperTheory_ConvolutionTheory_Loc_elemMatch
-- name    : UpperTheory.ConvolutionTheory.Loc.elemMatch
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:21:46.490127+00:00
-- url     : https://prove2.me/theorems/1d92b807-145e-5c0f-85ee-76ef71de25f7
-- title:
--   Loc: elem Match
-- statement:
--   The Loc construction uses the elem Match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ElemMatch.lean#L343-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ElemMatch.lean#L343-L445

import Definitions.hex_28.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Match
import Definitions.hex_d9.hex_80.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Bridge
import Definitions.hex_71.hex_1b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ConjDesc
import Definitions.hex_f0.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_NormInj
import Definitions.hex_01.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_SgIterateEqSelf
import Definitions.hex_da.hex_f6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ContractI
import Definitions.hex_63.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_StrictNormal
import Definitions.hex_9a.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_UnitNorm
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_76.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ElemMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets PositivityTheory.Rg.Tf.Loc UpperTheory.ConvolutionTheory.Loc
open GlobalTheory.SmGL hiding iwahori

theorem UpperTheory.ConvolutionTheory.Loc.elemMatch :
    ∀ (k E : Type) [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
        [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
        [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E], IsUnramifiedLoc k E → ∀ σ : E ≃ₐ[k] E, (∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) →
      ∀ (n : ℕ) [MeasurableSpace (GL (Fin n) E)] [BorelSpace (GL (Fin n) E)] [MeasurableSpace (GL (Fin n) k)] [BorelSpace (GL (Fin n) k)]
        (μE : Measure (GL (Fin n) E)) (μk : Measure (GL (Fin n) k)), μE.IsHaarMeasure → μk.IsHaarMeasure → ∀ ϖ : kˣ, IsUniformiser (ϖ : k) → ∀ a : Fin n → ℤ, StrictlyDominant a →
        Match σ μE μk (iwahoriFn E (incl (diagPow ϖ a)))
          ((((μE (iwahori (m := n) E)).toReal / (μk (iwahori (m := n) k)).toReal : ℝ) : ℂ) •
            iwahoriFn k (diagPow ϖ fun i => (Module.finrank k E : ℤ) * a i)) := by sorry
