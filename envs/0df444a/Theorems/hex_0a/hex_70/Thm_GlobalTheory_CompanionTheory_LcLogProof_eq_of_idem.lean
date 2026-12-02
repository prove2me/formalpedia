-- Prove2me | Theorems.hex_0a.hex_70.Thm_GlobalTheory_CompanionTheory_LcLogProof_eq_of_idem
-- name    : GlobalTheory.CompanionTheory.LcLogProof.eq_of_idem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:44:10.742178+00:00
-- url     : https://prove2.me/theorems/0a70db34-8c7e-52ab-a176-d66c836df4c1
-- title:
--   Lc Log Proof: eq of idem
-- statement:
--   The Lc Log Proof construction uses the eq of idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdemMulEqZero.lean#L17-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdemMulEqZero.lean#L17-L38

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_9b.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdemMulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LcLogProof
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.LcLogProof.eq_of_idem (A : PAlg l) {a b : A.W} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (h : a.coeff 0 = b.coeff 0) : a = b := by sorry
