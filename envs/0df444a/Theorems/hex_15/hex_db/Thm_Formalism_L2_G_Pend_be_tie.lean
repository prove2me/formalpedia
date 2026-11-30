-- Prove2me | Theorems.hex_15.hex_db.Thm_Formalism_L2_G_Pend_be_tie
-- name    : Formalism.L2.G.Pend.be_tie
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:13:02.826642+00:00
-- url     : https://prove2.me/theorems/15db9ca9-931a-4d67-9920-f1c51e563f5b
-- title:
--   Pend: be tie
-- statement:
--   The Pend construction uses the be tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CoeffOneLNe.lean#L117-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CoeffOneLNe.lean#L117-L121

import Definitions.hex_f9.hex_87.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSq
import Definitions.hex_1a.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCpAlgebraMap
import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open MvPowerSeries Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p : ℕ} [Fact p.Prime] (g : G1 p)
variable {g}
variable (g)
variable {g}

theorem Formalism.L2.G.Pend.be_tie (hOk : g.Ok) {ep : ℂ_[p]} (hep : ep ≠ 0) (h : BeRat g ep) :
    subst ![C ep * g.lg (X (0 : Fin 2)), C ep * g.lg (X (1 : Fin 2))] (map (k0ToC p) (beOf g ep)) =
      g.be (X (0 : Fin 2)) (X (1 : Fin 2)) := by sorry
