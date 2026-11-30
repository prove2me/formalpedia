-- Prove2me | solution 1 for N4Code.distances_flip2_htrue_hfalse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:28:03.409136+00:00
-- url     : https://prove2.me/submissions/11bb6078-123b-4403-8301-f381712a13c6

import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Theorems.hex_f4.hex_d2.Thm_N4Code_flipTwoBits_involutive
import Theorems.hex_a7.hex_7c.Thm_N4Code_dRow12_flip2_sub_two

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t₁ t₂ : Fin n) (htne : t₁ ≠ t₂)
    (h1 : C t₁ = col1) (h7 : C t₂ = col7) (y : Word n)
    (hy1 : y t₁ = true) (hy2 : y t₂ = false) :
    dO C (flipTwoBits t₁ t₂ y) = dOp2 C t₁ t₂ y ∧
      dP C (flipTwoBits t₁ t₂ y) + 2 = dP C y ∧
      dOp2 C t₁ t₂ (flipTwoBits t₁ t₂ y) = dO C y ∧
      dPp2 C t₁ t₂ (flipTwoBits t₁ t₂ y) = dP C y := by
  constructor
  · rfl
  · constructor
    · unfold dP
      exact (dRow12_flip2_sub_two C t₁ t₂ htne h1 h7 y hy1 hy2).2
    · constructor
      · unfold dOp2
        rw [flipTwoBits_involutive t₁ t₂ y]
      · unfold dPp2
        rw [flipTwoBits_involutive t₁ t₂ y]
end N4Code
