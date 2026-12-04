-- Prove2me | Theorems.hex_20.hex_90.Thm_GlobalTheory_CompanionTheory_ACrisMod_tau_smul
-- name    : GlobalTheory.CompanionTheory.ACrisMod.tau_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:46:43.120528+00:00
-- url     : https://prove2.me/theorems/2090f5bb-710d-5562-bdcf-d0dd402f33da
-- title:
--   ACris Mod: tau smul
-- statement:
--   The ACris Mod construction uses the tau smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisLevelOneFacts.lean#L145-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisLevelOneFacts.lean#L145-L147

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_48.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExpansionSurjectiveAdditiveLinearStatement
import Definitions.hex_9c.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExpansionEqZeroIffCoeffsMemStatement
import Definitions.hex_91.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctorialityOfPeriodRingMapsStatement
import Definitions.hex_a5.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisLevelOneFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ACrisMod
variable {l : ℕ} [Fact l.Prime]
attribute [local instance] modAcr

theorem GlobalTheory.CompanionTheory.ACrisMod.tau_smul (A : PAlg l) (a : Ainf l) (x : Nm l ⊗[Ob l] A.A) :
    tau A (a.coeff 0 • x) = algebraMap (Ainf l) (A.Acr 1) a * tau A x := by sorry
