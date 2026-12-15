-- Prove2me | solution 1 for TCS500.Atlas.TCS0722
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:44:45.520039+00:00
-- url     : https://prove2.me/submissions/cb32a41f-59f7-4924-a53b-913feb256684
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6e.hex_fc.Def_TCS500_B_Riemannian
import Theorems.hex_5a.hex_ad.Thm_TCS500_Full_B_Riemannian_tcs0722_acc1

noncomputable section

theorem solution : TCS500.Full.B.Riemannian.tcs0722 := by
  unfold TCS500.Full.B.Riemannian.tcs0722
  obtain ⟨P, C, a, b, hC, ha, hb, h⟩ :=
    TCS500.Full.B.Riemannian.tcs0722_acc1
  refine ⟨P, C, a, b, hC, ha, hb, ?_⟩
  intro d M hM hComp hConn hSep G x₀ r L K ε basis O
    hd hr hL hK hpos hle htr hlm hbc horth
  exact h d M G x₀ r L K ε basis O
    hd hr hL hK hpos (le_trans hle (by norm_num)) htr hlm hbc horth

end
