-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.partialH_eq_shiftedLpNorm_of_three_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:00:55.237465+00:00
-- url     : https://prove2.me/submissions/fe5c8649-436d-46d1-8594-a69fd215f2a0

import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Definitions.hex_fa.hex_38.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OutsideGradient
import Theorems.hex_b3.hex_da.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialG_le_lpNorm

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution
    (data : LowerCompletionData p d T) {t : ℕ}
    (hp : 1 ≤ p) (hdelta : 0 ≤ data.delta)
    (hxi : ∀ i ≤ t, data.xi i = 1 ∨ data.xi i = -1)
    (hres : ResistingMaximumAt data t)
    (hH : ∀ x, data.partialH t x =
      max (data.partialG t x / 2) (lpNorm p x - 3 / 2))
    {x : Point d} (hx : 3 ≤ lpNorm p x) :
    data.partialH t x = lpNorm p x - 3 / 2 := by
  rw [hH]
  apply max_eq_right
  have hG := partialG_le_lpNorm data hp hdelta hxi hres x
  linarith
end V7.Stage5AboveTwoLowerS5A2Envelope
