-- Prove2me | Theorems.hex_0f.hex_3b.Thm_GlobalTheory_CompanionTheory_PerfectAlg_exists_theta_mod
-- name    : GlobalTheory.CompanionTheory.PerfectAlg.exists_theta_mod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:59:40.827296+00:00
-- url     : https://prove2.me/theorems/0f3b24b7-faf5-514f-93be-77703aeca0fc
-- title:
--   Perfect Alg: exists theta mod
-- statement:
--   The Perfect Alg construction uses the exists theta mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsThetaKernelEqFiltrationOne.lean#L10-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsThetaKernelEqFiltrationOne.lean#L10-L24

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_a5.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMapsSurjectiveWithKernelsStatement
import Definitions.hex_70.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsThetaKernelEqFiltrationOne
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfectAlg

theorem GlobalTheory.CompanionTheory.PerfectAlg.exists_theta_mod {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ) :
    ∃ θ : A.Acr n →+* A.Un n, (∀ x : A.W, θ (A.toAcr n x) = Ideal.Quotient.mk _ (A.th x)) ∧
      RingHom.ker θ = A.Fil n 1 := by sorry
