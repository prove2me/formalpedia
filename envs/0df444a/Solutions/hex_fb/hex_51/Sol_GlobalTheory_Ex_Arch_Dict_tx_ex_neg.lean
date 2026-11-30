-- Prove2me | solution 1 for GlobalTheory.Ex.Arch.Dict.tx_ex_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:44:48.858306+00:00
-- url     : https://prove2.me/submissions/657e6b09-b7bd-4126-a810-a2c638faed8d

import Mathlib
import Definitions.hex_8e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ReframeSt
import Definitions.hex_af.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistTerms
import Definitions.hex_bf.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxStOfPtSt
import Theorems.hex_85.hex_19.Thm_GlobalTheory_Ex_Arch_Dict_tx_ex_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
variable {O : Type} [CommRing O] [StarRing O] {N : NumD ℂ} {B : AnArc O}
open GlobalTheory.Ex.Arch.Dict
variable (d : Dict N B)
namespace GlobalTheory.Ex.Arch.Dict
theorem _root_.solution (x : Fin B.gB → ℂ) : d.ex (-x) = (d.ex x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← d.ab.1, neg_add_cancel, d.tx_ex_zero])
end GlobalTheory.Ex.Arch.Dict
