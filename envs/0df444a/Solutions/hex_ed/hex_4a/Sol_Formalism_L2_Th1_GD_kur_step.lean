-- Prove2me | solution 1 for Formalism.L2.Th1.GD.kur_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:58:50.486166+00:00
-- url     : https://prove2.me/submissions/e9569d4c-1f42-4d46-891c-824bcd866dfe

import Definitions.hex_fa.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementE
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_4f.hex_9e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_Inertia
import Theorems.hex_cb.hex_65.Thm_Formalism_L2_Th1_GD_norm_p_pos
import Theorems.hex_c6.hex_f0.Thm_Formalism_L2_Th1_GD_norm_p_lt_one
import Theorems.hex_64.hex_2b.Thm_Formalism_InvariantFactorPaths_G7_DividedPowerNorms_norm_p_lt_one
import Theorems.hex_9d.hex_df.Thm_Formalism_InvariantFactorPaths_G7_DividedPowerNorms_norm_p_pos
import Theorems.hex_da.hex_7a.Thm_Formalism_InvariantFactorPaths_G7_LemOne_norm_p_lt_one
import Theorems.hex_28.hex_27.Thm_Formalism_L2_Th1_D_kurUnram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.L2.Th1.GD
theorem _root_.solution {a : ℂ_[p]} (ha : a ∈ MaximalUnramifiedExtension p) (m : ℤ) (h : ‖a‖ < ‖(p : ℂ_[p])‖ ^ m) :
    ‖a‖ ≤ ‖(p : ℂ_[p])‖ ^ (m + 1) := by
  by_cases h0 : a = 0
  · rw [h0, norm_zero]
    exact (zpow_pos norm_p_pos _).le
  · obtain ⟨k, hk⟩ := Formalism.L2.Th1.D.kurUnram p a ha h0
    rw [hk] at h ⊢
    have h1 : m < k := (zpow_lt_zpow_iff_right_of_lt_one₀ norm_p_pos norm_p_lt_one).1 h
    exact (zpow_le_zpow_iff_right_of_lt_one₀ norm_p_pos norm_p_lt_one).2 (by omega)
end Formalism.L2.Th1.GD
