-- Prove2me | Theorems.hex_35.hex_5e.Thm_GlobalTheory_CompanionTheory_LatOKElem_exists_data
-- name    : GlobalTheory.CompanionTheory.LatOKElem.exists_data
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:20:59.82068+00:00
-- url     : https://prove2.me/theorems/355e27fd-bebe-5177-bf6a-3b1162e5f0cd
-- title:
--   Lat OKElem: exists data
-- statement:
--   The Lat OKElem construction uses the exists data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegerMemLatticeSubBound.lean#L192-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegerMemLatticeSubBound.lean#L192-L246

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

theorem GlobalTheory.CompanionTheory.LatOKElem.exists_data (xa : PadicAlgCl l) (hx : ‖xa‖ ≤ 1) :
    ∃ (E₀ : ℤ_[l][X]) (a v w e : Ainf l) (c : ℕ),
      aeval xa (E₀.map (PadicInt.Coe.ringHom (p := l))) = 0 ∧
      ((theta0 l a : OC l) : ℂ_[l]) = (xa : ℂ_[l]) ∧
      (E₀.map (IsPerfectoidField.padicIntToWitt (K := ℂ_[l]) l)).eval a = xi0 l * e ∧
      (E₀.map (IsPerfectoidField.padicIntToWitt (K := ℂ_[l]) l)).derivative.eval a * v =
        (l : Ainf l) ^ c + xi0 l * w := by sorry
