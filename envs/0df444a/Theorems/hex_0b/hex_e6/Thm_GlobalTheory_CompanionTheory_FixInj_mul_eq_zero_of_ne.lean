-- Prove2me | Theorems.hex_0b.hex_e6.Thm_GlobalTheory_CompanionTheory_FixInj_mul_eq_zero_of_ne
-- name    : GlobalTheory.CompanionTheory.FixInj.mul_eq_zero_of_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:51:36.828204+00:00
-- url     : https://prove2.me/theorems/0be62748-81ec-5102-a115-326c3ae0994e
-- title:
--   Fix Inj: mul eq zero of ne
-- statement:
--   The Fix Inj construction uses the mul eq zero of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentSumInjective.lean#L68-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentSumInjective.lean#L68-L89

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_2a.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentSumInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FixInj
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.FixInj.mul_eq_zero_of_ne (A : PAlg l) (n : ℕ) [NeZero (l ^ n)] (e e' : ZMod (l ^ n) → A.A)
    (he : CompleteOrthogonalIdempotents e) (he' : CompleteOrthogonalIdempotents e')
    (hs : A.idemSum n e = A.idemSum n e') {a b : ZMod (l ^ n)} (hab : a ≠ b) :
    e a * e' b = 0 := by sorry
