-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.wts_of_params
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:38:28.450047+00:00
-- url     : https://prove2.me/submissions/d2b32ff0-6b4c-4397-a3c0-4a69b7f71e8d

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_81.hex_b5.Thm_Formalism_MainNotions_flipTwoThree_lamCol_int
import Theorems.hex_c6.hex_37.Thm_Formalism_MainNotions_flipTwoThree_wts_lam
import Theorems.hex_4b.hex_cf.Thm_Formalism_MainNotions_flipTwoThree_wts_w
import Theorems.hex_1c.hex_ef.Thm_Formalism_MainNotions_flipTwoThree_wts_first
import Theorems.hex_f4.hex_93.Thm_Formalism_MainNotions_flipTwoThree_wts_last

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
theorem _root_.solution {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (Cn : ℝ) (hCn : 3 ≤ Cn)
    (hx : 4 ≤ L.sc.x) (hX : L.sc.x ≤ L.sc.X') (u : D.what₂.Word) :
    Wts D u Cn L.sc.x L.sc.b L.sc.b' L.Sc L.etaSz := by
  intro τ
  obtain ⟨a1, a2⟩ := wts_lam P Cn hCn u τ
  obtain ⟨b1, b2, b3⟩ := wts_w P hx hX u τ
  exact ⟨fun i hi => lamCol_int D u τ i hi, a1, a2, b1, b2, b3, wts_first P hX u τ, wts_last P hX u τ⟩
end Formalism.MainNotions.flipTwoThree
