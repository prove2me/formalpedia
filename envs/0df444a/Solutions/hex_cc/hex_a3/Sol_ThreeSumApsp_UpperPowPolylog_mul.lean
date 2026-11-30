-- Prove2me | solution 1 for ThreeSumApsp.UpperPowPolylog.mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:07:10.967411+00:00
-- url     : https://prove2.me/submissions/e1447f22-f29d-47bf-8f7b-6513eeb9b219

import Definitions.hex_fe.hex_5f.Def_Submission_ThreeSumApsp_Util_Asymptotics_PowLittleO
import Definitions.hex_d2.hex_fa.Def_Submission_ThreeSumApsp_Util_Asymptotics_UpperBounds
import Theorems.hex_9f.hex_32.Thm_ThreeSumApsp_UpperBigOPow_mono_left
import Theorems.hex_3c.hex_5a.Thm_ThreeSumApsp_IsPowPolylog_upperPowPolylog
import Theorems.hex_ab.hex_3a.Thm_ThreeSumApsp_UpperPowPolylog_mono_left
import Theorems.hex_f6.hex_70.Thm_ThreeSumApsp_UpperPowPolylog_exists_isPowPolylog
import Theorems.hex_db.hex_24.Thm_ThreeSumApsp_UpperPowPolylog_isPowPolylog
import Theorems.hex_28.hex_85.Thm_ThreeSumApsp_UpperPowPolylog_mono
import Theorems.hex_e5.hex_2b.Thm_ThreeSumApsp_Dominated_mono_left
import Theorems.hex_26.hex_a4.Thm_ThreeSumApsp_Dominated_mul
import Theorems.hex_99.hex_2b.Thm_ThreeSumApsp_IsBigOPow_isPowPolylog
import Theorems.hex_23.hex_db.Thm_ThreeSumApsp_IsBigOPow_mono
import Theorems.hex_28.hex_c5.Thm_ThreeSumApsp_IsBigOPow_mono_left
import Theorems.hex_03.hex_02.Thm_ThreeSumApsp_IsBigOPow_mul
import Theorems.hex_f0.hex_42.Thm_ThreeSumApsp_IsPowLittleO_mono
import Theorems.hex_0f.hex_f7.Thm_ThreeSumApsp_IsPowLittleO_mul
import Theorems.hex_33.hex_84.Thm_ThreeSumApsp_IsPowPolylog_mono
import Theorems.hex_c5.hex_a3.Thm_ThreeSumApsp_IsPowPolylog_mono_left
import Theorems.hex_89.hex_e4.Thm_ThreeSumApsp_IsPowPolylog_mul


set_option autoImplicit false
section
open Filter Asymptotics
open ThreeSumApsp
variable {f f' g : ℕ → ℝ} {a b : ℝ}
open ThreeSumApsp.UpperPowPolylog
namespace ThreeSumApsp.UpperPowPolylog
theorem _root_.solution (hf : UpperPowPolylog f a) (hg : UpperPowPolylog g b)
    (hg0 : ∀ᶠ n in atTop, 0 ≤ g n) :
    UpperPowPolylog (fun n => f n * g n) (a + b) := by
  obtain ⟨F, -, hF, hfF⟩ := hf.exists_isPowPolylog
  exact (hF.mul (hg.isPowPolylog hg0)).upperPowPolylog.mono_left
    ((hfF.and hg0).mono fun n hn => mul_le_mul_of_nonneg_right hn.1 hn.2)
end ThreeSumApsp.UpperPowPolylog
