-- Prove2me | solution 1 for HKOT23.BHH.safeMixingWindow_frame_factor
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:01:35.927361+00:00
-- url     : https://prove2.me/submissions/59e8a98e-689b-47ed-af13-92ba62e765cd

import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_25.hex_8e.Thm_HKOT23_BHH_safeMixingWindow_bounds
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false

namespace HKOT23.BHH

theorem safeMixingWindow_moment_margin {r : ℕ} (hr : 0 < r) :
    2*r^2 ≤ 2^safeMixingWindow r := by
  have hp := (safeMixingWindow_bounds hr).2.2
  have h23 : r^2 ≤ r^3 := pow_le_pow_right' (by omega : 1 ≤ r) (by omega)
  nlinarith





end HKOT23.BHH

end
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {r : ℕ} (hr : 0 < r) (k : ℕ)
    (hk : HKOT23.BHH.safeMixingWindow r-1 ≤ k) :
    1+(r:ℝ)^2/(2:ℝ)^k ≤ 2 := by
  have hpos := (HKOT23.BHH.safeMixingWindow_bounds hr).1
  have hp := HKOT23.BHH.safeMixingWindow_moment_margin hr
  have he : 2^(HKOT23.BHH.safeMixingWindow r-1)*2=2^HKOT23.BHH.safeMixingWindow r := by
    rw [← pow_succ]
    congr 1
    omega
  have hp1 : r^2 ≤ 2^(HKOT23.BHH.safeMixingWindow r-1) := by nlinarith
  have hp2 : r^2 ≤ 2^k := hp1.trans (pow_le_pow_right' (by norm_num : 1 ≤ (2:ℕ)) hk)
  have hpR : (r:ℝ)^2 ≤ (2:ℝ)^k := by exact_mod_cast hp2
  have hd : (r:ℝ)^2/(2:ℝ)^k ≤ 1 := (div_le_one (by positivity)).mpr hpR
  linarith
