-- Prove2me | solution 1 for WlocSk.haar_measure_unipotent_nilradical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:15:51.899247+00:00
-- url     : https://prove2.me/submissions/260e6ec4-21e8-4e14-83c5-4ff5d25096e0

import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NotMidCases
import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_09.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_HaarWN
import Theorems.hex_fb.hex_f9.Thm_WlocSk_uw_finite
import Theorems.hex_b0.hex_b1.Thm_WlocSk_HM_haarNm_compact
import Theorems.hex_11.hex_45.Thm_WlocSk_HM_haarNm_haar
import Theorems.hex_ed.hex_60.Thm_WlocSk_HM_hmeas_haar
import Theorems.hex_b9.hex_3b.Thm_WlocSk_HM_uw_clsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open WlocSk
open HM
namespace WlocSk
theorem _root_.solution : HaarWN := by
  intro k r z hz hT
  exact ⟨hmeas (Formalism.QuantumDeterminants.UWset k r z) (uw_clsub z), haarNm k r, hmeas_haar _ _, haarNm_haar,
    uw_finite z hz hT, haarNm_compact⟩
end WlocSk
