-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PhGram.cc_add
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T08:50:19.162407+00:00
-- url     : https://prove2.me/submissions/bc48f4d2-a336-4659-8bd9-6b07f0df97b7

import Mathlib
import Definitions.hex_61.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_IntegralSubst
import Definitions.hex_8e.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BiadditiveCubes_ConstantCoeffLogEqZero
import Definitions.hex_86.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_HasSubstGood
import Theorems.hex_d5.hex_e2.Thm_PI_UnitaryGroupMassFormula_PhGram_cc_lg
import Theorems.hex_3b.hex_e6.Thm_PI_UnitaryGroupMassFormula_PhGram_cc_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.PhGram
open PI.FglGram
variable {p : ℕ} [Fact p.Prime]
variable {σ τ : Type*}
variable {l ex ph : PowerSeries ℂ_[p]}
namespace PI.UnitaryGroupMassFormula.PhGram
theorem _root_.solution (hD : Data l ex ph) {a b : MvPowerSeries σ ℂ_[p]} (ha : MvPowerSeries.constantCoeff a = 0)
    (hb : MvPowerSeries.constantCoeff b = 0) : MvPowerSeries.constantCoeff (add l ex a b) = 0 := by
  show MvPowerSeries.constantCoeff (pt ex (lg l a + lg l b)) = 0
  exact cc_pt hD (by rw [map_add, cc_lg hD ha, cc_lg hD hb, add_zero])
end PI.UnitaryGroupMassFormula.PhGram
