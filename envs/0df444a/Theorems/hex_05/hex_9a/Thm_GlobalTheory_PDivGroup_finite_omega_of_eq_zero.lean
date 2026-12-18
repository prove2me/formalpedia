-- Prove2me | Theorems.hex_05.hex_9a.Thm_GlobalTheory_PDivGroup_finite_omega_of_eq_zero
-- name    : GlobalTheory.PDivGroup.finite_omega_of_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:42:20.30649+00:00
-- url     : https://prove2.me/theorems/059aa8f0-c550-5c96-98b0-e9399d2ad293
-- title:
--   PDiv Group: finite omega of eq zero
-- statement:
--   The PDiv Group construction uses the finite omega of eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRigidExtensionsEqHeightAndDimAddDual.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRigidExtensionsEqHeightAndDimAddDual.lean#L11-L15

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_bd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeCotangentDimAddDualCotangentDimStatement
import Definitions.hex_06.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentDimAddDualCotangentDimLeHeightStatement
import Definitions.hex_c6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRigidExtensionsEqHeightAndDimAddDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.finite_omega_of_eq_zero {p : ℕ} {K : Type} [Field K] (h : (p : K) = 0)
    (G : PDivGroup p K) : Module.Finite K G.omega := by sorry
