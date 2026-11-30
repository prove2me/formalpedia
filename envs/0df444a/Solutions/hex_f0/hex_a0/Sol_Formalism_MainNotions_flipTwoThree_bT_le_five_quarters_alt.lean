-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.bT_le_five_quarters_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:23:58.734792+00:00
-- url     : https://prove2.me/submissions/6c29fdd2-ed76-44b8-ad7d-e224b2e8d14d

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_b7.hex_36.Thm_Formalism_MainNotions_flipTwoThree_base_sizes
import Theorems.hex_e5.hex_00.Thm_Formalism_MainNotions_flipTwoThree_five_le_k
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (t : D.host.TT) :
    (L.bT t : ℝ) ≤ 5 / 4 * L.sc.b' := by
  obtain ⟨-, -, -, -, -, -, s7⟩ := base_sizes P
  have hx := L.sc.one_lt_alt
  have hk5 : (5 : ℝ) ≤ D.R.k := by exact_mod_cast five_le_k D.R
  have hS0 := L.Sc_pos
  have h1 := P.bT_le t
  have h2 := P.rho_le
  unfold LevelStarExponents.rhoP at h2
  have hΛ : 0 < L.LaG := by
    have h3 := P.S_le
    by_contra hh
    have hh := not_lt.mp hh
    have : L.LaG * L.sc.b' / D.R.k ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hh s7.le) (by linarith)
    linarith
  have h4 : 0 ≤ P.Crho * Real.log L.sc.x * L.LaG / D.R.k := by
    have := Real.log_nonneg hx.le
    have := P.Crho_pos
    positivity
  have h5 : L.sc.x ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by norm_num)
  have h6 : LevelStarExponents.Nstar L * L.sc.x ^ L.sc.eps * L.LaG * L.sc.b' / D.R.k =
      (LevelStarExponents.Nstar L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k) * L.sc.b' := by ring
  have h7 : 4 * LevelStarExponents.Nstar L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k =
      4 * (LevelStarExponents.Nstar L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k) := by ring
  rw [h6] at h1
  rw [h7] at h2
  nlinarith
end Formalism.MainNotions.flipTwoThree
