-- Prove2me | solution 1 for Formalism.L2.Th1.E.TransW.Sim.gaussOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:32:34.391612+00:00
-- url     : https://prove2.me/submissions/0f0ac0cd-b4ce-433c-b59d-f5911a0b2e04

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
theorem _root_.solution {f g : K⟦X⟧} (h : Sim f g) (hg : GaussOne g) : GaussOne f := by
  obtain ⟨ρ, hρ, rfl⟩ := h
  unfold GaussOne IntS at *
  obtain ⟨hI, n, hn⟩ := hg
  refine ⟨fun m => ?_, n, ?_⟩
  · rw [PowerSeries.coeff_C_mul, norm_mul, hρ, one_mul]
    exact hI m
  · rw [PowerSeries.coeff_C_mul, norm_mul, hρ, one_mul, hn]
end Sim
end Formalism.L2.Th1.E.TransW
