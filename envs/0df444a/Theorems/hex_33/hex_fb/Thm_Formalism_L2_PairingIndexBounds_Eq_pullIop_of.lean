-- Prove2me | Theorems.hex_33.hex_fb.Thm_Formalism_L2_PairingIndexBounds_Eq_pullIop_of
-- name    : Formalism.L2.PairingIndexBounds.Eq.pullIop_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:41:25.094834+00:00
-- url     : https://prove2.me/theorems/33fb560d-5007-56de-9fbf-73cee27f2b89
-- title:
--   Eq: pull Iop of
-- statement:
--   The Eq construction uses the pull Iop of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/PullIopOf.lean#L128-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/PullIopOf.lean#L128-L141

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
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}

theorem Formalism.L2.PairingIndexBounds.Eq.pullIop_of {B : Ker.Base D cc δ} (hL : B.LatAll) : PullIop D B.tor := by sorry
