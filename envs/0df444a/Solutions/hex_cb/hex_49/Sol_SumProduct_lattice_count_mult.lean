-- Prove2me | solution 1 for SumProduct.lattice_count_mult
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T02:38:41.617227+00:00
-- url     : https://prove2.me/submissions/00866a7c-5fbb-475e-a9be-99275ebf8030

import Definitions.hex_d6.hex_bd.Def_SumProduct_Boxes
import Definitions.hex_0a.hex_44.Def_SumProduct_Blichfeldt
import Definitions.hex_65.hex_0c.Def_SumProduct_UnitSeparation
import Definitions.hex_e1.hex_b5.Def_SumProduct_GoldenRatio
import Definitions.hex_19.hex_6b.Def_SumProduct_CubeSectionHensley
import Definitions.hex_99.hex_51.Def_SumProduct_MultiplicativeCount
import Theorems.hex_2c.hex_b7.Thm_SumProduct_boxMult_card_ge
import Theorems.hex_f8.hex_84.Thm_SumProduct_boxMult_card_le

set_option autoImplicit true
open scoped NumberField
open Pointwise
open SumProduct
namespace SumProduct
theorem _root_.solution (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (d : ℕ) (hd : Module.finrank ℚ K = d) (Y : ℝ) (hY : 1 ≤ Y) :
    Y ^ (d - 1) / (Real.sqrt d * NumberField.Units.regulator K) ≤ (boxMult K Y).card ∧
      ((boxMult K Y).card : ℝ) ≤ 10 * (5 * Y + 1) ^ (d - 1) :=
  ⟨boxMult_card_ge d hd Y hY, boxMult_card_le hd Y hY⟩
end SumProduct
