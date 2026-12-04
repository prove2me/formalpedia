-- Prove2me | Theorems.hex_2c.hex_2f.Thm_Formalism_L2_PairingIndexBounds_Eq_SquareSplitPairs_mem_homL
-- name    : Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs.mem_homL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:46:38.44106+00:00
-- url     : https://prove2.me/theorems/2c2f66d2-ce34-56c8-be78-ad177f959051
-- title:
--   Square Split Pairs: mem hom L
-- statement:
--   The Square Split Pairs construction uses the mem hom L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SquareSplitPairs/HomLMulPres.lean#L19-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SquareSplitPairs/HomLMulPres.lean#L19-L37

import Definitions.hex_3f.hex_e1.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_SplitPair
import Definitions.hex_7e.hex_97.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_HomLMulPres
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

theorem Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs.mem_homL {N N' : ℕ} {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} {A : Matrix (Fin N') (Fin N) D.host.E} :
    A ∈ TaylorLogMetric.homL D L L' ↔ ∀ x ∈ L, A *ᵥ x ∈ L' := by sorry
