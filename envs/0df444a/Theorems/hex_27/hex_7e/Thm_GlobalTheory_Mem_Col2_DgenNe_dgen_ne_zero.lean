-- Prove2me | Theorems.hex_27.hex_7e.Thm_GlobalTheory_Mem_Col2_DgenNe_dgen_ne_zero
-- name    : GlobalTheory.Mem.Col2.DgenNe.dgen_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:48:59.356515+00:00
-- url     : https://prove2.me/theorems/277eba83-f8f1-525c-b76f-01e3a642b7b9
-- title:
--   Dgen Ne: dgen ne zero
-- statement:
--   The Dgen Ne construction uses the dgen ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntMemInverseHalfDifferent.lean#L42-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntMemInverseHalfDifferent.lean#L42-L110

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_ca.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntMemInverseHalfDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DgenNe

theorem GlobalTheory.Mem.Col2.DgenNe.dgen_ne_zero : ∀ {R : Ranks} (H : Host R) (cD : Tau R → ℂ), Th.IsDgen H (embT H) cD → ∀ τ, cD τ ≠ 0 := by sorry
