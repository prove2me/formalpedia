-- Prove2me | Theorems.hex_2b.hex_d2.Thm_GlobalTheory_PDiv_HeightOnePrim_apply_eq_zero_of_mem_sq
-- name    : GlobalTheory.PDiv.HeightOnePrim.apply_eq_zero_of_mem_sq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:06:39.125188+00:00
-- url     : https://prove2.me/theorems/2bd2586d-601d-5c65-984d-76f3b2dacb34
-- title:
--   Height One Prim: apply eq zero of mem sq
-- statement:
--   The Height One Prim construction uses the apply eq zero of mem sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HopfHeightOnePrimitiveEqZeroOfZeroDifferential.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HopfHeightOnePrimitiveEqZeroOfZeroDifferential.lean#L14-L28

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_de.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualHeightOneAdjoinPrimitiveEqTopStatement
import Definitions.hex_88.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HopfHeightOnePrimitiveEqZeroOfZeroDifferential
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDiv.HeightOnePrim

theorem GlobalTheory.PDiv.HeightOnePrim.apply_eq_zero_of_mem_sq {K H : Type} [Field K] [CommRing H] [HopfAlgebra K H]
    [IsCocomm K H] [Module.Finite K H] {φ : CartierDual K H} (hφ : cobOne K (CartierDual K H) φ = 0) {b : H}
    (hb : b ∈ augIdeal K H ^ 2) : φ b = 0 := by sorry
