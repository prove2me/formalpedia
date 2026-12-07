-- Prove2me | solution 2 for ReciprocityTheory.PGsh.Up.FrobeniusGroupField.smul_top_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:00:23.851265+00:00
-- url     : https://prove2.me/submissions/3363307c-6ba2-4bca-b1dd-9aeb0c833106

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
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
