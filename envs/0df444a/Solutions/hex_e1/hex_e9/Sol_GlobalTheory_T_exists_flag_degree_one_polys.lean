-- Prove2me | solution 1 for GlobalTheory.T.exists_flag_degree_one_polys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:32:17.465839+00:00
-- url     : https://prove2.me/submissions/fcdff26b-2b33-476e-8f85-b45e3e050d41

import Mathlib
import Definitions.hex_6f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsFlagDegreeOnePolys
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_32.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsFlagDegreeOnePolysStatement
import Theorems.hex_1a.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Top_testForms_sh_tot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (j : ℕ) (τ : Ψ), 1 ≤ j → j < N → (∃ Q : RP Ψ N, Q.IsHomogeneous (dimFl Ψ N) ∧ degFl Q = 1) ∧ ∃ Q : RP Ψ N, Q.IsHomogeneous (dimFl Ψ N - 1) ∧ degFl (pkLow j τ 1 * Q) = 1 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Top.testForms_sh_tot | exact GlobalTheory.CompanionTheory.Ar.Top.testForms_sh_tot | (intros; apply GlobalTheory.CompanionTheory.Ar.Top.testForms_sh_tot <;> assumption)
end _root_.GlobalTheory.T
