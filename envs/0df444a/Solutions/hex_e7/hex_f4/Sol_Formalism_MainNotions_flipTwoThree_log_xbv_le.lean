-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.log_xbv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:23:00.439554+00:00
-- url     : https://prove2.me/submissions/eb54a2a1-c8da-4591-8b9f-dc5c5bb9fb3d

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_c0.hex_06.Thm_Formalism_MainNotions_flipTwoThree_two_le_rdE
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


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
theorem _root_.solution {D : D7} (L : SizeData₂ D)
    (hlx : 7 * Real.log L.sc.x ≤ L.sc.L)
    (hln : Real.log D.R.n ≤ 3 * Real.log L.sc.x)
    (hq : Real.log D.host.q ≤ L.sc.L) (hd : Real.log D.host.d ≤ L.sc.L)
    (hrd : D.host.rdE ≤ 2 * (D.R.n : ℝ) ^ 2 * Real.sqrt ((D.host.q : ℝ) * D.host.d)) :
    Real.log (L.sc.x * L.sc.b * D.host.v) ≤ 3 * L.sc.L := by
  have hb0 : 0 < L.sc.b := Real.exp_pos _
  have hx0 : 0 < L.sc.x := by linarith [L.sc.one_lt_alt]
  have hv0 : 0 < D.host.v := by
    unfold Host.v
    have := two_le_rdE D.host
    linarith
  rw [Real.log_mul (by positivity) hv0.ne', Real.log_mul hx0.ne' hb0.ne']
  have hlb : Real.log L.sc.b = L.sc.L := Real.log_exp _
  have hq0 : 0 < (D.host.q : ℝ) := by exact_mod_cast D.host.hyp.1.pos
  have hd0 : 0 < (D.host.d : ℝ) := by exact_mod_cast D.host.hyp.2.1.pos
  have hn0 : 0 < (D.R.n : ℝ) := by
    have : 1 ≤ D.R.n := D.R.ord_pos
    exact_mod_cast this
  have hv : D.host.v ≤ (D.R.n : ℝ) ^ 2 * Real.sqrt ((D.host.q : ℝ) * D.host.d) := by
    unfold Host.v
    linarith
  have hs0 : 0 < Real.sqrt ((D.host.q : ℝ) * D.host.d) := Real.sqrt_pos.mpr (by positivity)
  have hlv := Real.log_le_log hv0 hv
  rw [Real.log_mul (pow_pos hn0 2).ne' hs0.ne', Real.log_pow, Real.log_sqrt (by positivity),
    Real.log_mul hq0.ne' hd0.ne'] at hlv
  rw [hlb]
  push_cast at hlv
  linarith
end Formalism.MainNotions.flipTwoThree
