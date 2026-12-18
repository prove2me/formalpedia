-- Prove2me | Theorems.hex_46.hex_43.Thm_GlobalTheory_T_mem_kernel_ideal_of_app_eq_zero_field
-- name    : GlobalTheory.T.mem_kernel_ideal_of_app_eq_zero_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:29:18.94111+00:00
-- url     : https://prove2.me/theorems/46432b8d-0218-5979-9eb6-9c99b45c90d7
-- title:
--   T: mem kernel ideal of app eq zero field
-- statement:
--   The T construction uses the mem kernel ideal of app eq zero field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemKernelIdealOfAppEqZeroFieldStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemKernelIdealOfAppEqZeroFieldStatement.lean#L9-L10

import Mathlib
import Definitions.hex_a0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKernelIdealOfAppEqZeroField
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_16.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKernelIdealOfAppEqZeroFieldStatement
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

theorem GlobalTheory.T.mem_kernel_ideal_of_app_eq_zero_field : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (G H : PDivGroup p K) (f : G ⟶ H) (g : H ⟶ G), f ≫ g = (p : ℤ_[p]) • 𝟙 G → g ≫ f = (p : ℤ_[p]) • 𝟙 H → ∀ a : G.A 1, g.app 1 a = 0 → a ∈ kerIdeal (f.app 1) := by sorry
