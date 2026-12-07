-- Prove2me | Theorems.hex_39.hex_3e.Thm_GlobalTheory_FrameSylvester_neg_card_eq_sig
-- name    : GlobalTheory.FrameSylvester.neg_card_eq_sig
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:08:23.708889+00:00
-- url     : https://prove2.me/theorems/393ea0bd-d3de-5113-b973-df60a5cedfd4
-- title:
--   Frame Sylvester: neg card eq sig
-- statement:
--   The Frame Sylvester construction uses the neg card eq sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CardNegativeSignsDiagonalFrameEqSignature.lean#L14-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CardNegativeSignsDiagonalFrameEqSignature.lean#L14-L56

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSignatureFstUniqueSylvester
import Definitions.hex_c6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSignatureFromBlocks
import Definitions.hex_7e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardNegativeSignsDiagonalFrameEqSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameSylvester

theorem GlobalTheory.FrameSylvester.neg_card_eq_sig : ∀ {D : D7} (V : HSp D), V.SigOK → ∀ (A : Fr V) (τ : D.what₂.Tau),
    (Finset.univ.filter fun a => A.ε τ a = false).card = (V.sig (tauE D τ)).2 := by sorry
