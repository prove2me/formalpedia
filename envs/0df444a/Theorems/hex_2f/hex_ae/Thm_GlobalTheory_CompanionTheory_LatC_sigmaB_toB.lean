-- Prove2me | Theorems.hex_2f.hex_ae.Thm_GlobalTheory_CompanionTheory_LatC_sigmaB_toB
-- name    : GlobalTheory.CompanionTheory.LatC.sigmaB_toB
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:22:00.403601+00:00
-- url     : https://prove2.me/theorems/2faeeb6c-1f1c-5c7b-b2cd-e51f87441f1b
-- title:
--   Lat C: sigma B to B
-- statement:
--   The Lat C construction uses the sigma B to B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelToBGaloisEquivariant.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelToBGaloisEquivariant.lean#L20-L30

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_6b.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBGaloisEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatC

theorem GlobalTheory.CompanionTheory.LatC.sigmaB_toB {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M) (k : ℕ) :
    ∀ (g : K.fixingSubgroup) (x y : (per l K).P), (per l K).σ g x = y →
      (lev h k).σB g ((lev h k).toB x) = (lev h k).toB y := by sorry
