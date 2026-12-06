-- Prove2me | Theorems.hex_23.hex_b2.Thm_GlobalTheory_T_teichmuller_mu_reduction_compat
-- name    : GlobalTheory.T.teichmuller_mu_reduction_compat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:42:15.195346+00:00
-- url     : https://prove2.me/theorems/23b26d20-4d70-5c1b-8bb4-0d23fb23f753
-- title:
--   T: teichmuller mu reduction compat
-- statement:
--   The T construction uses the teichmuller mu reduction compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TeichmullerMuReductionCompatStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TeichmullerMuReductionCompatStatement.lean#L7-L8

import Mathlib
import Definitions.hex_55.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerMuReductionCompat
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_91.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerMuReductionCompatStatement
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.teichmuller_mu_reduction_compat : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : CrystallineSemistableComparison.Res l K) {N : ℕ} (hT : Mid.TeichmullerCongruence r N) (M : Model l K) (n j : ℕ) (t : Mid.HM r M (n + 1) j), B.redHc (B.schFn M.p) (okToOC l K) true (Nat.le_succ n) j (Mid.mu r M (n + 1) j hT t) = Mid.mu r M n j hT ((redT r M (Nat.le_succ n)).pull j t) := by sorry
