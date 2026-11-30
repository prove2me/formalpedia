-- Prove2me | solution 1 for ThreeSum.TernaryHybridResources.power_meets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:07:26.244967+00:00
-- url     : https://prove2.me/submissions/b8dd27e6-07ab-49d4-b715-9c0e717b32b7

import Definitions.hex_1d.hex_8d.Def_Submission_ThreeSum_PolynomialResources
import Definitions.hex_b8.hex_e3.Def_Submission_ThreeSum_ArithmeticStageBounds
import Definitions.hex_e1.hex_8d.Def_Submission_ThreeSum_LightBruteThreeSum
import Definitions.hex_00.hex_1d.Def_Submission_ThreeSum_LightNatPower
import Definitions.hex_6b.hex_bc.Def_Submission_ThreeSum_TernaryHybridResources
import Theorems.hex_3a.hex_0d.Thm_ThreeSum_TernaryHybridResources_scalar_word_of_ok
import Theorems.hex_74.hex_15.Thm_ThreeSum_TernaryHybridResources_power_word_of_ok
import Theorems.hex_16.hex_78.Thm_ThreeSum_LightBalancedOffset_program_meets
import Theorems.hex_a3.hex_0c.Thm_ThreeSum_LightCapacity_program_meets
import Theorems.hex_f4.hex_98.Thm_ThreeSum_LightClassFilter_program_meets
import Theorems.hex_47.hex_ce.Thm_ThreeSum_LightColorIndex_program_meets
import Theorems.hex_b4.hex_33.Thm_ThreeSum_LightColorParameters_program_meets
import Theorems.hex_a3.hex_ec.Thm_ThreeSum_LightCyclic_program_meets
import Theorems.hex_a2.hex_25.Thm_ThreeSum_LightKaratsuba_program_meets
import Theorems.hex_1b.hex_b8.Thm_ThreeSum_LightLookupSum_program_meets
import Theorems.hex_8c.hex_ca.Thm_ThreeSum_LightMaskErase_program_meets
import Theorems.hex_1a.hex_45.Thm_ThreeSum_LightModuloCounts_program_meets
import Theorems.hex_66.hex_60.Thm_ThreeSum_LightNatPower_program_meets
import Theorems.hex_0e.hex_35.Thm_ThreeSum_LightResidueHistogram_program_meets
import Theorems.hex_7f.hex_c0.Thm_ThreeSum_LightSmallDivide_program_meets


set_option autoImplicit false
open ThreeSum ThreeSum.TernaryHybridResources
open Light StageBounds ArithmeticStageBounds
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
variable (fastNeed : ℕ → ℕ → Light.Need)
namespace ThreeSum.TernaryHybridResources
theorem _root_.solution {lim : Limits} {κ cutoff n U free d : ℕ} (μ : ℕ→ℤ)
    (H : (need fastNeed κ cutoff n U).Ok lim free d) :
    Meets lim LightNatPower.program 0 (d+1) [n,κ] μ (LightNatPower.time κ)
      (fun r ν => r=((n^κ : ℕ) : ℤ) ∧ ν=μ) := by
  apply LightNatPower.program_meets μ
  · exact (Int.ofNat_le.mpr (show κ≤n+κ+cutoff+U+(n+1)^(κ+1)+10 by omega)).trans
      (scalar_word_of_ok fastNeed H)
  · intro i hi
    exact power_word_of_ok fastNeed H hi
end ThreeSum.TernaryHybridResources
