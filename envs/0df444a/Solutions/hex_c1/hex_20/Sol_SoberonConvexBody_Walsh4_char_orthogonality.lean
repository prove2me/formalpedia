-- Prove2me | solution 1 for SoberonConvexBody.Walsh4.char_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:56:03.792894+00:00
-- url     : https://prove2.me/submissions/0c5dbdb2-2f6f-4889-aee1-e0a4792b74a2

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Theorems.hex_7f.hex_21.Thm_SoberonConvexBody_Walsh4_charZ_orthogonality

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Walsh4
theorem _root_.solution (s t : Pattern) :
    (∑ I : Index, char I s * char I t) = if s = t then 16 else 0 := by
  have h := charZ_orthogonality s t
  change (∑ I : Index, ((charZ I s : ℝ) * (charZ I t : ℝ))) = if s = t then (16 : ℝ) else 0
  norm_cast
  rw [h]
  split_ifs <;> rfl
end SoberonConvexBody.Walsh4
