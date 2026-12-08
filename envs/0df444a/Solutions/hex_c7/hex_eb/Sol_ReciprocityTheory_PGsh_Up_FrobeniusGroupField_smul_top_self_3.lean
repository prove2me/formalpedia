-- Prove2me | solution 3 for ReciprocityTheory.PGsh.Up.FrobeniusGroupField.smul_top_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:50:20.318491+00:00
-- url     : https://prove2.me/submissions/f4e4af8f-a1b0-4126-b298-bda70863a7a5

import Mathlib
import Definitions.hex_ab.hex_29.Def_ReciprocityTheory_DualLattices_IsAdicCompleteOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IsLocalRing
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Up.FrobeniusGroupField
variable {p : ℕ} [hp : Fact p.Prime]
theorem solution (k : ℕ) :
    ((maximalIdeal ℤ_[p]) ^ k • ⊤ : Submodule ℤ_[p] ℤ_[p]) = (maximalIdeal ℤ_[p]) ^ k := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold maximalIdeal; first | rfl | simp_all | ring | omega | grind | aesop)
