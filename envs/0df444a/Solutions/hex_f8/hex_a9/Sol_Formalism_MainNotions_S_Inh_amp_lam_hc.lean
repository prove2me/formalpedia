-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_lam_hc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:43:27.038004+00:00
-- url     : https://prove2.me/submissions/271668f2-9780-425c-a2ee-db2c41448b3e

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Theorems.hex_6f.hex_fc.Thm_Formalism_MainNotions_S_Inh_amp_lam_lo
import Theorems.hex_c3.hex_e8.Thm_Formalism_MainNotions_S_Inh_amp_lam_hi
import Theorems.hex_42.hex_ca.Thm_Formalism_MainNotions_S_Inh_amp_lam_gap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (k r N M : ℕ) (hN : 1 ≤ N) : IsHCParam (amp_lam k r N M) := by
  refine ⟨fun s s' h => ?_, fun s => ?_⟩
  · have h3 := amp_lam_gap k r N M s s' h
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  · by_cases h1 : s.val < k - 1
    · refine ⟨(N : ℤ) * ((k : ℤ) - (s.val : ℤ)), ?_⟩
      rw [amp_lam_lo k r N M s h1]
      push_cast
      ring
    · refine ⟨-(M : ℤ) - (N : ℤ) * (s.val : ℤ), ?_⟩
      rw [amp_lam_hi k r N M s h1]
      push_cast
      ring
end Formalism.MainNotions.S.Inh
