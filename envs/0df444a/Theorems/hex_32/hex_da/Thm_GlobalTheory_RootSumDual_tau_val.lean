-- Prove2me | Theorems.hex_32.hex_da.Thm_GlobalTheory_RootSumDual_tau_val
-- name    : GlobalTheory.RootSumDual.tau_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:00:11.464181+00:00
-- url     : https://prove2.me/theorems/32da0459-73d2-56aa-a564-96047fb00c94
-- title:
--   Root Sum Dual: tau val
-- statement:
--   The Root Sum Dual construction uses the tau val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagRootSumDualEqSymmetricEdgeSum.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagRootSumDualEqSymmetricEdgeSum.lean#L21-L21

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_ea.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagRootSumDualEqSymmetricEdgeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RootSumDual

theorem GlobalTheory.RootSumDual.tau_val {ρ k n : ℕ} (hn : n = 2 * ρ + k + 1) (i : Fin n) : (tau hn i).val = dualIdx ρ k i.val := by sorry
