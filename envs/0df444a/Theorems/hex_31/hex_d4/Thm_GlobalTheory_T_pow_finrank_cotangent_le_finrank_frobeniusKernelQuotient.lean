-- Prove2me | Theorems.hex_31.hex_d4.Thm_GlobalTheory_T_pow_finrank_cotangent_le_finrank_frobeniusKernelQuotient
-- name    : GlobalTheory.T.pow_finrank_cotangent_le_finrank_frobeniusKernelQuotient
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:22:19.214934+00:00
-- url     : https://prove2.me/theorems/31d49bd0-9e0e-51bd-a687-a741eee084eb
-- title:
--   T: pow finrank cotangent le finrank frobenius Kernel Quotient
-- statement:
--   The T construction uses the pow finrank cotangent le finrank frobenius Kernel Quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowFinrankCotangentLeFinrankFrobeniusKernelQuotiStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowFinrankCotangentLeFinrankFrobeniusKernelQuotiStatement.lean#L7-L8

import Mathlib
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Mathlib
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_e1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuotiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup Coalgebra Bialgebra
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pow_finrank_cotangent_le_finrank_frobeniusKernelQuotient : ∀ (p : ℕ) [Fact p.Prime] (k H : Type) [Field k] [CharP k p] [CommRing H] [HopfAlgebra k H] [Module.Finite k H], p ^ Module.finrank k (Cot k H) ≤ Module.finrank k (H ⧸ frobKerIdeal p k H) := by sorry
