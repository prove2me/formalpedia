-- Prove2me | solution 1 for P2M_Formalism_L2_LocGap_Gal__Q_cyc_8ab027618f2c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:07:40.569309+00:00
-- url     : https://prove2.me/submissions/42bbf6ca-4eef-478c-9d13-03747a715e64

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_fa.hex_4c.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormSubToZModPowVal
import Theorems.hex_cf.hex_f6.Thm_P2M_Formalism_L2_LocGap_Gal__Q_coe_017e37cbeac0
import Theorems.hex_43.hex_87.Thm_P2M_Formalism_L2_LocGap_Gal__Z_spec_bfa7af2a3ce7
import Theorems.hex_00.hex_82.Thm_Formalism_L2_LocGap_Gal_norm_sub_toZModPow_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable (l : ℕ) [Fact l.Prime]
variable {l}
namespace Formalism.L2.LocGap.Gal
theorem _root_.solution (g : GQ l) (m : ℕ) (ζ : Om l) (h : ζ ^ (l ^ m) = 1) :
    ∃ a : ℕ, ‖(χQ l g : ℚ_[l]) - (a : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(m : ℤ)) ∧ g ζ = ζ ^ a := by
  refine ⟨_, ?_, χZ_spec g m ζ h⟩
  rw [χQ_coe]
  have h2 := norm_sub_toZModPow_val ((χZ l g : ℤ_[l]ˣ) : ℤ_[l]) m
  rw [PadicInt.norm_def] at h2
  push_cast at h2
  exact h2
end Formalism.L2.LocGap.Gal
