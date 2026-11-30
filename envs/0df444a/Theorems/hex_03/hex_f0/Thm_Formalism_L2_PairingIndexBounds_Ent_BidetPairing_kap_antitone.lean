-- Prove2me | Theorems.hex_03.hex_f0.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_kap_antitone
-- name    : Formalism.L2.PairingIndexBounds.Ent.BidetPairing.kap_antitone
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:22:16.882124+00:00
-- url     : https://prove2.me/theorems/03f0efe8-6fa9-5346-a50b-673df0907340
-- title:
--   Bidet Pairing: kap antitone
-- statement:
--   The Bidet Pairing construction uses the kap antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L187-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L187-L192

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
variable {n : ℕ} {μ : Fin n → ℕ}

theorem Formalism.L2.PairingIndexBounds.Ent.BidetPairing.kap_antitone (hμ : Antitone μ) (c : ℕ) : Antitone fun t : Fin n => c - μ t.rev := by sorry
