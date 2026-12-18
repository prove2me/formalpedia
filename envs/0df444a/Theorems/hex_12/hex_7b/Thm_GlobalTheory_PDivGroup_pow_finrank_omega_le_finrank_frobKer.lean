-- Prove2me | Theorems.hex_12.hex_7b.Thm_GlobalTheory_PDivGroup_pow_finrank_omega_le_finrank_frobKer
-- name    : GlobalTheory.PDivGroup.pow_finrank_omega_le_finrank_frobKer
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:06:51.638176+00:00
-- url     : https://prove2.me/theorems/127b3c9b-c50a-5b8d-bbec-e2318d64d0f7
-- title:
--   PDiv Group: pow finrank omega le finrank frob Ker
-- statement:
--   The PDiv Group construction uses the pow finrank omega le finrank frob Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowFinrankOmegaLeFinrankFrobeniusKernel.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowFinrankOmegaLeFinrankFrobeniusKernel.lean#L12-L29

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_7c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLeFrobeniusKernelMulSpanPrimePowersStatement
import Definitions.hex_7a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankSpanPowPDivGroupLevelLeStatement
import Definitions.hex_53.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRigidExtensionsEqHeightAndDimAddDualStatement
import Definitions.hex_9a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankOmegaLeFinrankFrobeniusKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.pow_finrank_omega_le_finrank_frobKer : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (h : (p : K) = 0)
    (G : PDivGroup p K), ∀ r : ℕ,
    (p ^ r) ^ Module.finrank K G.omega ≤ Module.finrank K (G.A r ⧸ frobKerIdeal (p ^ r) K (G.A r)) := by sorry
