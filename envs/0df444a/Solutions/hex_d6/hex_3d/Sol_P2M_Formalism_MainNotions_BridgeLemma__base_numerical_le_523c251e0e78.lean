-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__base_numerical_le_523c251e0e78
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:10:14.239249+00:00
-- url     : https://prove2.me/submissions/a82557cf-1a6a-4b30-8c3e-d82aa3bb6cda

import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Definitions.hex_2a.hex_47.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleAllConstants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.HermitianLatticeCounting
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (k s b B : ℝ) (hb2 : 2 ≤ b) (hk0 : 0 ≤ k) (hkB : k ≤ B) (hs0 : 0 ≤ s) (hs : s ≤ b) :
    2 * k * s * 2 * 9 ≤ b ^ 7 * B := by
  have hB : 0 ≤ B := hk0.trans hkB
  have h64 : (2 : ℝ) ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ (by norm_num) hb2 6
  have hks : k * s ≤ B * b := mul_le_mul hkB hs hs0 hB
  have hBb : 0 ≤ B * b := mul_nonneg hB (by linarith)
  calc 2 * k * s * 2 * 9 = 36 * (k * s) := by ring
    _ ≤ 36 * (B * b) := by linarith
    _ ≤ b ^ 6 * (B * b) := by
        apply mul_le_mul_of_nonneg_right _ hBb
        norm_num at h64; linarith
    _ = b ^ 7 * B := by ring
end Formalism.MainNotions.BridgeLemma₂
