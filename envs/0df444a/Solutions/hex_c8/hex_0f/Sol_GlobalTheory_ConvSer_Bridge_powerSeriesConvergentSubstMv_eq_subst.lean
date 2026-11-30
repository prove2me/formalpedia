-- Prove2me | solution 1 for GlobalTheory.ConvSer.Bridge.powerSeriesConvergentSubstMv_eq_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:04:07.384474+00:00
-- url     : https://prove2.me/submissions/0296cacf-96e4-4b62-b83a-14ef1346900f

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_d0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConvergentSubstOneVariableAndFormalAgreement
import Theorems.hex_1a.hex_af.Thm_GlobalTheory_ConvSer_Bridge_powerSeriesConvergentSubstMv_eq_mv
import Theorems.hex_0a.hex_f7.Thm_GlobalTheory_ConvSer_Bridge_csub_eq_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConvSer GlobalTheory.ConvSer.Bridge
variable {K : Type} [NormedField K]
namespace GlobalTheory.ConvSer.Bridge
theorem _root_.solution {τ : Type} (a : MvPowerSeries τ K) (f : PowerSeries K)
    (ha : MvPowerSeries.constantCoeff a = 0) : csub1 a f = f.subst a := by
  rw [powerSeriesConvergentSubstMv_eq_mv, csub_eq_subst _ _ (fun _ => ha)]
  rfl
end GlobalTheory.ConvSer.Bridge
