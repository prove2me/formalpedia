-- Prove2me | solution 1 for GlobalTheory.T.centralizer_finitely_generated_mod_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:59:42.890042+00:00
-- url     : https://prove2.me/submissions/b465e8d1-a2d3-4563-a057-a24c19c8cee9

import Mathlib
import Definitions.hex_9e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFinitelyGeneratedModOpen
import Mathlib
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_ce.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFinitelyGeneratedModOpenStatement
import Theorems.hex_97.hex_7b.Thm_GlobalTheory_CentFG_centralizer_le_closure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKRes
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] K → ∀ (n r : ℕ), 0 < r →
    ∀ N : GL (Fin n) (GlobalTheory.LKRes.KQ p K r), N.val.charpoly.Separable →
    ∃ G : Finset (GL (Fin n) (GlobalTheory.LKRes.KQ p K r)), (∀ g ∈ G, g ∈ Subgroup.centralizer {N}) ∧
      Subgroup.centralizer {N} ≤ Subgroup.closure ((G : Set (GL (Fin n) (GlobalTheory.LKRes.KQ p K r))) ∪
        ((Subgroup.centralizer {N} ⊓ GlobalTheory.LKRes.Kres p K n r : Subgroup _) : Set (GL (Fin n) (GlobalTheory.LKRes.KQ p K r)))) := by
  first | (exact @GlobalTheory.CentFG.centralizer_le_closure) | (exact GlobalTheory.CentFG.centralizer_le_closure) | (intros; apply GlobalTheory.CentFG.centralizer_le_closure <;> assumption)
end _root_.GlobalTheory.T
