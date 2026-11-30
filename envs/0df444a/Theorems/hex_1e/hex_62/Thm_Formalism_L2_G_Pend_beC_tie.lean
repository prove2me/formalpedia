-- Prove2me | Theorems.hex_1e.hex_62.Thm_Formalism_L2_G_Pend_beC_tie
-- name    : Formalism.L2.G.Pend.beC_tie
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:31:27.245604+00:00
-- url     : https://prove2.me/theorems/1e62bd08-f79b-4005-8938-393d55fc87f1
-- title:
--   Pend: be C tie
-- statement:
--   The Pend construction uses the be C tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CoeffOneLNe.lean#L86-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CoeffOneLNe.lean#L86-L103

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

theorem Formalism.L2.G.Pend.beC_tie (hex : PowerSeries.constantCoeff g.ex = 0) (hinv : PowerSeries.subst g.ex g.l = PowerSeries.X)
    {ep : ℂ_[p]} (hep : ep ≠ 0) :
    subst ![C ep * g.lg (X (0 : Fin 2)), C ep * g.lg (X (1 : Fin 2))] (beC g ep) =
      g.be (X (0 : Fin 2)) (X (1 : Fin 2)) := by sorry
