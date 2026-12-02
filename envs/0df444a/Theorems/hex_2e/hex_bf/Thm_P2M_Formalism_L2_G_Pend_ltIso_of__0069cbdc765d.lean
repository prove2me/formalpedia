-- Prove2me | Theorems.hex_2e.hex_bf.Thm_P2M_Formalism_L2_G_Pend_ltIso_of__0069cbdc765d
-- name    : P2M_Formalism_L2_G_Pend_ltIso_of__0069cbdc765d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:03:14.091514+00:00
-- url     : https://prove2.me/theorems/2ebf9739-d2c1-42e2-b6f0-c9e7ab598f41
-- title:
--   P2 M Formalism L2 G Pend lt Iso of  0069cbdc765d: P2 M Formalism L2 G Pend lt Iso of  0069cbdc765d
-- statement:
--   The P2 M Formalism L2 G Pend lt Iso of  0069cbdc765d construction uses the P2 M Formalism L2 G Pend lt Iso of  0069cbdc765d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L372-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L372-L379

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}

theorem P2M_Formalism_L2_G_Pend_ltIso_of__0069cbdc765d (g : G1 p) (hOk : g.Ok) {c : ℂ_[p]} (hc1 : ‖c‖ = 1)
    (hΘ : IntegralW (g.pt (MvPowerSeries.C c * Formalism.MainNotions.GL3Theta.logF p) : MvPowerSeries Unit ℂ_[p])) : LTIso g := by sorry

alias «Formalism».«L2».«G».«Pend».«ltIso_of'» := P2M_Formalism_L2_G_Pend_ltIso_of__0069cbdc765d
