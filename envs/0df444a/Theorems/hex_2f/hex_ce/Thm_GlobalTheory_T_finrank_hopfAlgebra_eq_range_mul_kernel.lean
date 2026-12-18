-- Prove2me | Theorems.hex_2f.hex_ce.Thm_GlobalTheory_T_finrank_hopfAlgebra_eq_range_mul_kernel
-- name    : GlobalTheory.T.finrank_hopfAlgebra_eq_range_mul_kernel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T02:27:00.229489+00:00
-- url     : https://prove2.me/theorems/2fce46f3-6c02-501a-b07b-72accfc17144
-- title:
--   T: finrank hopf Algebra eq range mul kernel
-- statement:
--   The T construction uses the finrank hopf Algebra eq range mul kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankHopfAlgebraEqRangeMulKernelStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankHopfAlgebraEqRangeMulKernelStatement.lean#L8-L9

import Mathlib
import Definitions.hex_83.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankHopfAlgebraEqRangeMulKernel
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_af.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankHopfAlgebraEqRangeMulKernelStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_hopfAlgebra_eq_range_mul_kernel : ∀ (k : Type) [Field k] (A : Type) [CommRing A] [HopfAlgebra k A] [IsCocomm k A] [Module.Finite k A] (C : Type) [CommRing C] [HopfAlgebra k C] [IsCocomm k C] [Module.Finite k C] (f : C →ₐc[k] A), Module.finrank k A = Module.finrank k (LinearMap.range (f : C →ₐ[k] A).toLinearMap) * Module.finrank k (A ⧸ kerIdeal f) := by sorry
