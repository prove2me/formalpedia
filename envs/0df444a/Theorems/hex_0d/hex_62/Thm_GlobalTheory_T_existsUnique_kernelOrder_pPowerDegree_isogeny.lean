-- Prove2me | Theorems.hex_0d.hex_62.Thm_GlobalTheory_T_existsUnique_kernelOrder_pPowerDegree_isogeny
-- name    : GlobalTheory.T.existsUnique_kernelOrder_pPowerDegree_isogeny
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T02:47:10.988639+00:00
-- url     : https://prove2.me/theorems/0d62664f-9810-5103-9535-ff497dbb4de8
-- title:
--   T: exists Unique kernel Order p Power Degree isogeny
-- statement:
--   The T construction uses the exists Unique kernel Order p Power Degree isogeny property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueKernelOrderPPowerDegreeIsogenyStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueKernelOrderPPowerDegreeIsogenyStatement.lean#L8-L9

import Mathlib
import Definitions.hex_5e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueKernelOrderPPowerDegreeIsogeny
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_d9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueKernelOrderPPowerDegreeIsogenyStatement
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

theorem GlobalTheory.T.existsUnique_kernelOrder_pPowerDegree_isogeny : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (G Q : PDivGroup p k) (q : G ⟶ Q), IsIsog q → ∃! e : ℕ, HasLogDeg q e := by sorry
