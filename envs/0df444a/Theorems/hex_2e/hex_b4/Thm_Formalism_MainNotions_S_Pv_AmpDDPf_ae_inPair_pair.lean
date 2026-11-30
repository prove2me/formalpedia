-- Prove2me | Theorems.hex_2e.hex_b4.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_ae_inPair_pair
-- name    : Formalism.MainNotions.S.Pv.AmpDDPf.ae_inPair_pair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T16:52:23.805148+00:00
-- url     : https://prove2.me/theorems/2eb4ab86-a623-506a-8ae0-693a9ee05124
-- title:
--   Amp DDPf: ae in Pair pair
-- statement:
--   The Amp DDPf construction uses the ae in Pair pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/AeInPairPair.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/AeInPairPair.lean#L14-L26

import Definitions.hex_7c.hex_be.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_SigmaFiniteOfWeight
import Definitions.hex_dc.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_AeInPairPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}

theorem Formalism.MainNotions.S.Pv.AmpDDPf.ae_inPair_pair (L : LocBessel k r) : ∀ᵐ p ∂(pairMeas L), InPair L p := by sorry
