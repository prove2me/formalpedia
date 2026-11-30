-- Prove2me | Theorems.hex_23.hex_39.Thm_UpperTheory_ConvolutionTheory_Loc_sg_iterate_apply
-- name    : UpperTheory.ConvolutionTheory.Loc.sg_iterate_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:30:46.814652+00:00
-- url     : https://prove2.me/theorems/2339d4f3-08e7-5e73-a8f3-4943b68963c3
-- title:
--   Loc: sg iterate apply
-- statement:
--   The Loc construction uses the sg iterate apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/SgIterateEqSelf.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/SgIterateEqSelf.lean#L13-L19

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_01.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_SgIterateEqSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.Loc
variable {E : Type} [Field E] {n : ℕ}

theorem UpperTheory.ConvolutionTheory.Loc.sg_iterate_apply (σ : E ≃+* E) (q : ℕ) (x : GL (Fin n) E) (i j : Fin n) :
    (((sg σ)^[q] x : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) i j = σ^[q] ((x : Matrix (Fin n) (Fin n) E) i j) := by sorry
