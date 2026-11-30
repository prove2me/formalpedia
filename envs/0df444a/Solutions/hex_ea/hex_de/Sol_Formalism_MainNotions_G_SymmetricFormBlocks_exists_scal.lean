-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.exists_scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:34:22.955664+00:00
-- url     : https://prove2.me/submissions/c93f2837-b9a0-4175-b8f2-73e32e8cd326

import Definitions.hex_fc.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_GoodCountMem
import Definitions.hex_e3.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DegFactNeZero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.GM Formalism.GM.M Formalism.GM.ProjS
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] (m Mx : ℕ) (hm : m ≠ 0) (h : padicValNat p m ≤ Mx) :
    ∃ c : ℤ_[p], (c : ℚ_[p]) * (m : ℚ_[p]) = (p : ℚ_[p]) ^ Mx := by
  have hm' : (m : ℚ_[p]) ≠ 0 := by exact_mod_cast hm
  have hn : ‖(m : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p m : ℤ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation hm', Padic.valuation_natCast]
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  refine ⟨⟨(p : ℚ_[p]) ^ Mx / m, ?_⟩, ?_⟩
  · rw [norm_div, norm_pow, Padic.norm_p, hn, div_le_one (zpow_pos hp0 _), inv_pow, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ hp1 (by omega)
  · show (p : ℚ_[p]) ^ Mx / m * m = _
    field_simp
end Formalism.MainNotions.G.SymmetricFormBlocks
