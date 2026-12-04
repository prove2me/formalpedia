-- Prove2me | Theorems.hex_13.hex_82.Thm_GlobalTheory_CompanionTheory_LatOKElem_exists_poly
-- name    : GlobalTheory.CompanionTheory.LatOKElem.exists_poly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:21:09.189347+00:00
-- url     : https://prove2.me/theorems/138272dc-ca9d-5c43-82a1-e5c0c5ab7b2a
-- title:
--   Lat OKElem: exists poly
-- statement:
--   The Lat OKElem construction uses the exists poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegerMemLatticeSubBound.lean#L149-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegerMemLatticeSubBound.lean#L149-L164

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_9a.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegerMemLatticeSubBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatOKElem
variable (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.LatOKElem.exists_poly (xa : PadicAlgCl l) (hx : ‖xa‖ ≤ 1) :
    ∃ E₀ : ℤ_[l][X], aeval xa (E₀.map (PadicInt.Coe.ringHom (p := l))) = 0 ∧
      aeval xa (E₀.map (PadicInt.Coe.ringHom (p := l))).derivative ≠ 0 := by sorry
