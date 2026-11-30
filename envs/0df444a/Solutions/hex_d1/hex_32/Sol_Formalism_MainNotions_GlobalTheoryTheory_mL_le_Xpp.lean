-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.mL_le_Xpp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:57:20.533492+00:00
-- url     : https://prove2.me/submissions/af744b74-e8bd-4e4d-a32c-5311c05ea003

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_f4.hex_91.Thm_Formalism_MainNotions_GlobalTheoryTheory_Xpp_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_04.hex_ea.Thm_Formalism_MainNotions_J_Xpp_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution (R : Ranks) (s : Scale) : (R.m : ℝ) * s.L ≤ 2 * s.X'' R.n := by
  have hx1 := s.one_lt_alt
  have hn : 0 < R.n := by unfold Ranks.n; positivity
  have hn' : (1 : ℝ) ≤ R.n := by exact_mod_cast hn
  have hX : 1 ≤ s.X' := Real.one_le_exp (Real.rpow_nonneg (by linarith) _)
  have hL : s.L ≤ s.x := by
    have : s.x ^ s.eps ≤ s.x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [s.eps_lt])
    rwa [Real.rpow_one] at this
  have hL0 : 0 ≤ s.L := Real.rpow_nonneg (by linarith) _
  have hm : (R.m : ℝ) ≤ 2 * R.n := by
    have h2 : R.m ≤ 2 * R.n := by unfold Ranks.n; exact R.m_le_f
    exact_mod_cast h2
  rw [Xpp_eq s R.n hn]
  have h3 : (R.m : ℝ) * s.L ≤ 2 * R.n * s.x := mul_le_mul hm hL hL0 (by linarith)
  have h4 : s.x * R.n ≤ s.x * R.n * s.X' := le_mul_of_one_le_right (by nlinarith) hX
  linarith
end Formalism.MainNotions.GlobalTheoryTheory
