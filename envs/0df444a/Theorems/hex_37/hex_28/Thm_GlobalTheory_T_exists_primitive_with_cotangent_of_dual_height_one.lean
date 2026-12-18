-- Prove2me | Theorems.hex_37.hex_28.Thm_GlobalTheory_T_exists_primitive_with_cotangent_of_dual_height_one
-- name    : GlobalTheory.T.exists_primitive_with_cotangent_of_dual_height_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:28:03.13309+00:00
-- url     : https://prove2.me/theorems/37287581-911e-522c-b63c-b16e147b501e
-- title:
--   T: exists primitive with cotangent of dual height one
-- statement:
--   The T construction uses the exists primitive with cotangent of dual height one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveWithCotangentOfDualHeightOneStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveWithCotangentOfDualHeightOneStatement.lean#L9-L10

import Mathlib
import Definitions.hex_fd.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveWithCotangentOfDualHeightOne
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_ab.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveWithCotangentOfDualHeightOneStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_primitive_with_cotangent_of_dual_height_one : ∀ (p : ℕ) [Fact p.Prime] (K H : Type) [Field K] [CharP K p] [CommRing H] [HopfAlgebra K H] [IsCocomm K H] [Module.Finite K H], (∀ φ ∈ augIdeal K (CartierDual K H), φ ^ p = 0) → ∀ w : Cot K H, ∃ b : H, cobOne K H b = 0 ∧ dUnit K b = w := by sorry
