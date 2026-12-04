-- Prove2me | Theorems.hex_2e.hex_b1.Thm_GlobalTheory_CompanionTheory_FirstChernComparison_dd_dxi
-- name    : GlobalTheory.CompanionTheory.FirstChernComparison.dd_dxi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:15:24.269581+00:00
-- url     : https://prove2.me/theorems/2eb13c9d-b714-5663-a078-44dfc2b6cad9
-- title:
--   First Chern Comparison: dd dxi
-- statement:
--   The First Chern Comparison construction uses the dd dxi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitsAbs.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitsAbs.lean#L101-L105

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d8.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitsAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FirstChernComparison
open CrystallineSemistableComparison.CH
universe w w' u v u' v' u'' v''
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.FirstChernComparison.dd_dxi (k : Bool) (A : PAlg l) (n m : ℕ) : (DD k A n).dpow m (A.dxi n 1) = A.dxi n m := by sorry
