-- Prove2me | Theorems.hex_38.hex_f7.Thm_PositivityTheory_Tls2_Ming3_LawX_inv_natPow_rpow_neg_half_even_eq_pow
-- name    : PositivityTheory.Tls2.Ming3.LawX.inv_natPow_rpow_neg_half_even_eq_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:01:43.085154+00:00
-- url     : https://prove2.me/theorems/38f70f3d-1ae3-5240-8205-7d618c17f4c0
-- title:
--   Law X: inv nat Pow rpow neg half even eq pow
-- statement:
--   The Law X construction uses the inv nat Pow rpow neg half even eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/GermIntegrals/RealPowerProductEqOne.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/GermIntegrals/RealPowerProductEqOne.lean#L15-L22

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_85.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaPairDetTwist
import Definitions.hex_06.hex_15.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_RealPowerProductEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open PositivityTheory PositivityTheory.Tls2 PositivityTheory.Tls2.Ming3 PositivityTheory.Tls2.Ming3.LawX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Tls2.Ming3.LawX.inv_natPow_rpow_neg_half_even_eq_pow {A H : ℝ} (hA : 0 < A) (hH : 0 < H) (N r : ℝ) :
    A ^ (N / 2) * H ^ (-r / 2) * ((H⁻¹) ^ (-r) * A ^ (-N)) = A ^ (-N / 2) * H ^ (r / 2) := by sorry
