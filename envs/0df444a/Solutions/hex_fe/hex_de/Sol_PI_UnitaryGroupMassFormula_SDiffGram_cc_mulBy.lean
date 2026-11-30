-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.SDiffGram.cc_mulBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T11:55:27.196274+00:00
-- url     : https://prove2.me/submissions/bff3b67b-6f59-4e9f-8e92-a8baae3a9952

import Definitions.hex_ed.hex_b4.Def_Formalism_PeriodIntegrals_FglGram
import Definitions.hex_7b.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualGramSubstitution_BeMulByZero
import Definitions.hex_a6.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CubeFormalIdentities_CoeffPowMulPowEqZero
import Definitions.hex_75.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramDifferenceRenaming_RenGramRhs
import Theorems.hex_05.hex_2c.Thm_PI_UnitaryGroupMassFormula_SDiffGram_cc_lg
import Theorems.hex_75.hex_3e.Thm_PI_FglPhSplit_Wk_cc_psubst
import Theorems.hex_ac.hex_6e.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_expMv_zero
import Theorems.hex_b1.hex_da.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_good_add
import Theorems.hex_95.hex_90.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_good_sub
import Theorems.hex_e3.hex_8c.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_int_one
import Theorems.hex_13.hex_ed.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_simeq_iff_good
import Theorems.hex_9c.hex_67.Thm_PI_UnitaryGroupMassFormula_PhDualGram_cc_lin
import Theorems.hex_f6.hex_b2.Thm_PI_UnitaryGroupMassFormula_PhDualGram_ren_C
import Theorems.hex_eb.hex_5d.Thm_PI_UnitaryGroupMassFormula_PhDualGram_ren_PhOn
import Theorems.hex_70.hex_71.Thm_PI_UnitaryGroupMassFormula_PhDualGram_ren_X
import Theorems.hex_55.hex_77.Thm_PI_UnitaryGroupMassFormula_PhDualGram_ren_apply
import Theorems.hex_f6.hex_de.Thm_PI_UnitaryGroupMassFormula_PhDualGram_ren_be
import Theorems.hex_f3.hex_d1.Thm_PI_UnitaryGroupMassFormula_PhDualGram_ren_lin
import Theorems.hex_aa.hex_eb.Thm_PI_UnitaryGroupMassFormula_PhDualGram_ren_psubst
import Theorems.hex_6b.hex_95.Thm_PI_UnitaryGroupMassFormula_PhDualGram_simeq_ren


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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.SDiffGram
open PI.FglGram MvPowerSeries
open PI.UnitaryGroupMassFormula.PhDualGram (ren ren_apply ren_psubst ren_X ren_C simeq_ren cc_lin ren_lin ren_be ren_PhOn)
open PI.UnitaryGroupMassFormula.CubeRelationOfParallelogram (Good simeq_iff_good good_add good_sub expMv_zero int_one)
variable {p : ℕ} [Fact p.Prime] {l ex ph : PowerSeries ℂ_[p]}
namespace PI.UnitaryGroupMassFormula.SDiffGram
theorem _root_.solution (hex0 : PowerSeries.constantCoeff ex = 0) (hl0 : PowerSeries.constantCoeff l = 0)
    {σ : Type} (c : ℂ_[p]) {x : MvPowerSeries σ ℂ_[p]} (hx : constantCoeff x = 0) :
    constantCoeff (mulBy l ex c x) = 0 := by
  have h : constantCoeff (C c * lg l x) = 0 := by rw [map_mul, cc_lg hl0 hx, mul_zero]
  exact PI.FglPhSplit.Wk.cc_psubst _ hex0 h
end PI.UnitaryGroupMassFormula.SDiffGram
