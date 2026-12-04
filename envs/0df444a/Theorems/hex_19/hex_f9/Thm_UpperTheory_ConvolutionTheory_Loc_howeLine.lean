-- Prove2me | Theorems.hex_19.hex_f9.Thm_UpperTheory_ConvolutionTheory_Loc_howeLine
-- name    : UpperTheory.ConvolutionTheory.Loc.howeLine
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:03:26.7217+00:00
-- url     : https://prove2.me/theorems/19f98acd-89c3-50d8-93a9-d9174ec9a747
-- title:
--   Loc: howe Line
-- statement:
--   The Loc construction uses the howe Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/HoweLine.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/HoweLine.lean#L9-L21

import Definitions.hex_83.hex_88.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweInj
import Definitions.hex_03.hex_f1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweEx
import Definitions.hex_ed.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_WhitOne
import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_04.hex_85.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc

theorem UpperTheory.ConvolutionTheory.Loc.howeLine :
    ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) E) V), IsSmooth π → π.IsIrreducible → GlobalTheory.LocGL.IsGeneric π → ∀ ϖ : Eˣ, valuation E (ϖ : E) = uniformizer E → ∀ c : ℤ, ∃ a₀ : ℤ, ∀ a ≥ a₀,
      ∀ ψ : AddChar E Circle, HasConductor ψ (ϖ ^ (2 * a - c)) → Module.finrank ℂ (howeSpace π ψ (howeSet n ϖ a c)) = 1 := by sorry
