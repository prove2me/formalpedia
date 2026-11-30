-- Prove2me | solution 1 for QuarterSumLadder.ladder_fifth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T02:19:58.932912+00:00
-- url     : https://prove2.me/submissions/f7df0ccf-7acf-41ff-8377-3bb5e5edb4b4

module
public import Definitions.hex_c5.hex_c6.Def_QuarterSumLadder
public import Definitions.hex_53.hex_13.Def_QuarterSumLadder_Solution
public import Theorems.hex_d1.hex_17.Thm_QuarterSumLadder_fifth_threshold


set_option autoImplicit true
@[expose] public section
public section
open QuarterSumLadder
open Finset
variable {p : ℕ} [hp : Fact p.Prime]
namespace QuarterSumLadder
theorem _root_.solution {χ : MulChar (ZMod p) GaussianInt} (hp8 : p % 8 = 1) (hχ : orderOf χ = 4) :
    ((64 : ℤ) ∣ 2 * (Omega χ).norm ↔
        (32 : ℤ) ∣ 2 * (Omega χ).norm ∧ ((R χ 2 + R χ 3 : ℕ) : ℤ) % 4 = ((Q p / 2 : ℕ) : ℤ) % 4) ∧
      ((32 : ℤ) ∣ 2 * (Omega χ).norm →
        ((64 : ℤ) ∣ 2 * (Omega χ).norm ↔ (8 : ℤ) ∣ (Omega χ).re + (Omega χ).im)) :=
  fifth_threshold hp8 hχ
end QuarterSumLadder
