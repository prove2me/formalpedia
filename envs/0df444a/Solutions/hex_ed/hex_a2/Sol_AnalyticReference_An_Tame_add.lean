-- Prove2me | solution 1 for AnalyticReference.An.Tame.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:20:15.259909+00:00
-- url     : https://prove2.me/submissions/cf8e3ee0-4351-440e-8007-930089d403c7

import Definitions.hex_52.hex_e6.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0Logdet
import Definitions.hex_0a.hex_9c.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0LogNorm
import Theorems.hex_9e.hex_80.Thm_AnalyticReference_An_H_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open ReciprocityTheory.AnForm GlobalTheory.CompanionTheory.Ar Filter Topology
variable {n a : ℕ} {f g : (Fin n → ℂ) → ℝ}
namespace AnalyticReference.An
namespace Tame
theorem _root_.solution (hf : Tame a f) (hg : Tame a g) : Tame a fun t => f t + g t :=
  H.add hf hg
end Tame
end AnalyticReference.An
