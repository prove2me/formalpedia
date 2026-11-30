-- Prove2me | Theorems.hex_03.hex_e2.Thm_GlobalTheory_CompanionTheory_PerfFil_tensMap_eq_zero_of_mem
-- name    : GlobalTheory.CompanionTheory.PerfFil.tensMap_eq_zero_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:38:44.553131+00:00
-- url     : https://prove2.me/theorems/03e208a0-31e1-5faa-8cda-e9f7f3195ccc
-- title:
--   Perf Fil: tens Map eq zero of mem
-- statement:
--   The Perf Fil construction uses the tens Map eq zero of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorLiftSurjectiveKernelLevel.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorLiftSurjectiveKernelLevel.lean#L111-L113

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_0b.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationSpanDividedPowers
import Definitions.hex_de.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimePowAnnihilatorReductionStatement
import Definitions.hex_34.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorLiftKernelModPrimeStatement
import Definitions.hex_f4.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorLiftSurjectiveKernelLevel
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
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfFil
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)

theorem GlobalTheory.CompanionTheory.PerfFil.tensMap_eq_zero_of_mem (n : ℕ) (z : TensorProduct (Ainf l) (Acris l) A.W)
    (hz : z ∈ Ideal.span {(l : TensorProduct (Ainf l) (Acris l) A.W) ^ n}) : tensMap A n z = 0 := by sorry
