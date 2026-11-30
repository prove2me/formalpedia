-- Prove2me | Theorems.hex_3f.hex_50.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_card_fin_filter
-- name    : Formalism.L2.PairingIndexBounds.Ent.BidetPairing.card_fin_filter
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:22:19.054082+00:00
-- url     : https://prove2.me/theorems/3f50f23f-567d-5240-a32c-acc5fbd99a68
-- title:
--   Bidet Pairing: card fin filter
-- statement:
--   The Bidet Pairing construction uses the card fin filter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L83-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L83-L93

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open Formalism.L2.PairingIndexBounds.Ent.BidetPairing

theorem Formalism.L2.PairingIndexBounds.Ent.BidetPairing.card_fin_filter (c : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun k : Fin c => p k.val).card = ((Finset.range c).filter p).card := by sorry
