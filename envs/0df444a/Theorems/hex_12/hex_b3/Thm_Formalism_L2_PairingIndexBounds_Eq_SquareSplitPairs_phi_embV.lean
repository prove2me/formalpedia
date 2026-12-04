-- Prove2me | Theorems.hex_12.hex_b3.Thm_Formalism_L2_PairingIndexBounds_Eq_SquareSplitPairs_phi_embV
-- name    : Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs.phi_embV
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:47:06.274643+00:00
-- url     : https://prove2.me/theorems/12b33f73-babd-5f44-aae0-12604b83b593
-- title:
--   Square Split Pairs: phi emb V
-- statement:
--   The Square Split Pairs construction uses the phi emb V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SquareSplitPairs/HomLMulPres.lean#L87-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SquareSplitPairs/HomLMulPres.lean#L87-L93

import Definitions.hex_3f.hex_e1.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_SplitPair
import Definitions.hex_7e.hex_97.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_HomLMulPres
import Theorems.hex_99.hex_cf.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_phi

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
open Formalism.MainNotions Formalism.L2.PairingIndexBounds.Eq
variable {D : D7}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}

theorem Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs.phi_embV {N N' : ℕ} (M : Matrix (Fin N') (Fin N') D.host.E) (w : ℂ) (A : Matrix (Fin N') (Fin N) D.host.E) :
    phi M (w • TaylorLogMetric.embV D (TaylorLogMetric.tor0 D cc δ) A) = w • TaylorLogMetric.embV D (TaylorLogMetric.tor0 D cc δ) (M * A) := by sorry
