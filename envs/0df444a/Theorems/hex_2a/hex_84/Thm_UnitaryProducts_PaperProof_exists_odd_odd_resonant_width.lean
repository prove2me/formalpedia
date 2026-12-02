-- Prove2me | Theorems.hex_2a.hex_84.Thm_UnitaryProducts_PaperProof_exists_odd_odd_resonant_width
-- name    : UnitaryProducts.PaperProof.exists_odd_odd_resonant_width
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:28.741966+00:00
-- url     : https://prove2.me/theorems/2a8438b3-ec00-5fea-b531-bef313e97c9f
-- title:
--   Paper Proof: exists odd odd resonant width
-- statement:
--   Every positive open interval contains a width whose total phase at some
--   odd integer runtime is an odd multiple of pi. Thus the width divided by pi
--   is a ratio of odd integers, exactly as in the paper. The construction chooses
--   an odd denominator, rounds the lower endpoint upwards, then adds a half-period.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OddResonance.lean#L23-L55
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OddResonance.lean#L23-L55

module
public import Definitions.hex_83.hex_e4.Def_UnitaryProducts_PaperProof_ExamplesPi
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open scoped Topology
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.exists_odd_odd_resonant_width {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (ω : ℝ) (T m : ℕ), a < ω ∧ ω < b ∧ 0 < T ∧ Odd T ∧
      (T : ℝ) * ω = (2 * m + 1) * π := by sorry
