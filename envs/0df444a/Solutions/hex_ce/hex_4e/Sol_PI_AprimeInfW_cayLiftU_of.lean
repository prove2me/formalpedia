-- Prove2me | solution 1 for PI.AprimeInfW.cayLiftU_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:23:29.283064+00:00
-- url     : https://prove2.me/submissions/1976271d-fca2-4140-bad8-087966caf199

import Mathlib
import Definitions.hex_2b.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpProdSt
import Definitions.hex_57.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ChartChg
import Definitions.hex_bd.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpCut
import Theorems.hex_08.hex_09.Thm_PI_AprimeInfW_locChart_of_contDiff
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Metric Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped Classical
namespace PI.AprimeInfW
theorem _root_.solution (h : CayPsiU) : CayLiftU := by
  intro n ε m h' hmh horth ι η _ _ L₀ L₁
  obtain ⟨ψ, hc, h0, hd, hmeas, hev⟩ := h n ε m h' hmh horth ι η L₀ L₁
  obtain ⟨U, hU, hder, hinj, hcont, hdet, hdet1⟩ := locChart_of_contDiff ψ hc hd
  exact ⟨U ∩ _, Filter.inter_mem hU hev, ψ, fderiv ℝ ψ,
    fun p hp => (hder p hp.1).mono Set.inter_subset_left, hinj.mono Set.inter_subset_left, h0, hcont,
    hmeas, measurable_fderiv ℝ ψ, hdet, hdet1, fun p hp => hp.2⟩
end PI.AprimeInfW
