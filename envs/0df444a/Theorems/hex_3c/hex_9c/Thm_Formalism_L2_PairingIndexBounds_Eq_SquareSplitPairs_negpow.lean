-- Prove2me | Theorems.hex_3c.hex_9c.Thm_Formalism_L2_PairingIndexBounds_Eq_SquareSplitPairs_negpow
-- name    : Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs.negpow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:12:58.000306+00:00
-- url     : https://prove2.me/theorems/3c9caba5-230b-5372-a0bc-954569f85fed
-- title:
--   Square Split Pairs: negpow
-- statement:
--   The Square Split Pairs construction uses the negpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SquareSplitPairs/SumThreeComm.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SquareSplitPairs/SumThreeComm.lean#L81-L83

import Definitions.hex_7e.hex_97.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_HomLMulPres
import Definitions.hex_41.hex_c5.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_SumThreeComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs
open Formalism.MainNotions Formalism.L2.PairingIndexBounds.Eq Formalism.L2.Th1.H
variable {D : D7}
variable (D) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (N N' : ℕ)
variable {D cc δ N N'}

theorem Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs.negpow (b : ℤ) : ((-1 : ℂ) ^ b) = Complex.exp ((Real.pi : ℂ) * Complex.I * (b : ℂ)) := by sorry
