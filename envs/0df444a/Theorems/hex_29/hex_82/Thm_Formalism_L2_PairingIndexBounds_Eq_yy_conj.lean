-- Prove2me | Theorems.hex_29.hex_82.Thm_Formalism_L2_PairingIndexBounds_Eq_yy_conj
-- name    : Formalism.L2.PairingIndexBounds.Eq.yy_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:26:00.209084+00:00
-- url     : https://prove2.me/theorems/298234b1-9fef-5069-ba43-58db62276e45
-- title:
--   Eq: yy conj
-- statement:
--   The Eq construction uses the yy conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/PullIopOf.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/PullIopOf.lean#L32-L45

import Definitions.hex_59.hex_dd.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_GMConjTranspose
import Definitions.hex_96.hex_16.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_PullIopOf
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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.Th1.H
variable {D : D7}

theorem Formalism.L2.PairingIndexBounds.Eq.yy_conj {N N' : ℕ} (γ : Matrix (Fin N) (Fin N) D.host.E) (γ' : Matrix (Fin N') (Fin N') D.host.E)
    (h1 : (letI := D.host.cmStar; star γ * γ) = 1) {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} {A : Matrix (Fin N') (Fin N) D.host.E}
    (hA : A ∈ TaylorLogMetric.YYl D L L') :
    (letI := D.host.cmStar; γ' * A * star γ) ∈ TaylorLogMetric.YYl D (SDLat.smulLat γ L) (SDLat.smulLat γ' L') := by sorry
