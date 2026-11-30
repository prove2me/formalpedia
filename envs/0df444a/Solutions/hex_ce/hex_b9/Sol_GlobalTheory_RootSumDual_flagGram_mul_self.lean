-- Prove2me | solution 1 for GlobalTheory.RootSumDual.flagGram_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:03:33.636213+00:00
-- url     : https://prove2.me/submissions/50c650ab-42b0-4afc-939b-9f84d7332637

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_ea.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagRootSumDualEqSymmetricEdgeSum
import Theorems.hex_6a.hex_d2.Thm_GlobalTheory_RootSumDual_tau_tau
import Theorems.hex_39.hex_ec.Thm_GlobalTheory_RootSumDual_sgn_tau
import Theorems.hex_70.hex_55.Thm_GlobalTheory_RootSumDual_sgn_mul_self
import Theorems.hex_24.hex_ee.Thm_GlobalTheory_RootSumDual_flagGram_apply
import Theorems.hex_89.hex_be.Thm_GlobalTheory_RootSumDual_flagGram_mul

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
namespace GlobalTheory.RootSumDual
theorem _root_.solution (K : Type) [CommRing K] {ρ k n : ℕ} (hn : n = 2 * ρ + k + 1) :
    flagGram K n ρ k * flagGram K n ρ k = 1 := by
  ext i j
  rw [flagGram_mul K hn, flagGram_apply K hn, tau_tau, one_apply, sgn_tau]
  split_ifs with h h' h'
  · exact sgn_mul_self K ρ k i
  · exact absurd h.symm h'
  · exact absurd h'.symm h
  · exact mul_zero _
end GlobalTheory.RootSumDual
