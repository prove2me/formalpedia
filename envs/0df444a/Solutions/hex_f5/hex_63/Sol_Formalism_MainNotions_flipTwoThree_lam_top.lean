-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.lam_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:10:42.833053+00:00
-- url     : https://prove2.me/submissions/b9886cc5-9f19-43c7-b950-fcd4eae8dcf4

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_e5.hex_00.Thm_Formalism_MainNotions_flipTwoThree_five_le_k
import Theorems.hex_bf.hex_e6.Thm_Formalism_MainNotions_flipTwoThree_lamCol_real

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
theorem _root_.solution {D : D7} (L : SizeData₂ D) (u : D.what₂.Word) (τ : D.what₂.Tau) (t : D.host.TT)
    (ht : (D.eTau τ : D.R.GG) = D.R.tau1 t) :
    ((lamCol D u τ 0 : ℚ) : ℝ) = L.aT t ∧ ((lamCol D u τ (D.R.k - 1) : ℚ) : ℝ) = -(L.bT t : ℝ) := by
  have hk := five_le_k D.R
  have h0 : 0 < D.R.k := by omega
  obtain ⟨hu1, huk⟩ := L.top_u τ t h0 ht
  constructor
  · rw [lamCol_real D u τ 0 h0, D.hcW_first u τ h0, hu1]
    push_cast <;> ring
  · rw [lamCol_real D u τ (D.R.k - 1) (by omega), D.hcW_last u τ h0, huk]
    have hc : ((D.R.k - 1 : ℕ) : ℝ) = (D.R.k : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ D.R.k by omega), Nat.cast_one]
    rw [hc]
    ring
end Formalism.MainNotions.flipTwoThree
