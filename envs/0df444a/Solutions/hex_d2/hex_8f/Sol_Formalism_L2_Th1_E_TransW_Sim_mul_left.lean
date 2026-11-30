-- Prove2me | solution 1 for Formalism.L2.Th1.E.TransW.Sim.mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:31:39.584063+00:00
-- url     : https://prove2.me/submissions/4e048084-7091-4184-a0b9-62d63a6c6494

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.F (opU sgStar th0 taylor0)
open Formalism.L2.Th1.B (fExp)
open Formalism.L2.Th1.E.TransW
variable {K : Type} [NormedField K]
namespace Formalism.L2.Th1.E.TransW
namespace Sim
theorem _root_.solution (a : K⟦X⟧) {f g : K⟦X⟧} (h : Sim f g) : Sim (a * f) (a * g) := by
  obtain ⟨ρ, hρ, rfl⟩ := h
  exact ⟨ρ, hρ, by ring⟩
end Sim
end Formalism.L2.Th1.E.TransW
