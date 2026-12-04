-- Prove2me | Theorems.hex_04.hex_39.Thm_GlobalTheory_CompanionTheory_PerfFil_exists_dividedPowers_fil_pfil
-- name    : GlobalTheory.CompanionTheory.PerfFil.exists_dividedPowers_fil_pfil
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:32:28.755335+00:00
-- url     : https://prove2.me/theorems/0439220c-ca15-5b0d-a4c5-2a1ea9d14918
-- title:
--   Perf Fil: exists divided Powers fil pfil
-- statement:
--   The Perf Fil construction uses the exists divided Powers fil pfil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDividedPowersOnReductions.lean#L65-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDividedPowersOnReductions.lean#L65-L72

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_b3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerQuotientExists
import Definitions.hex_b5.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationMultiplicativeStatement
import Definitions.hex_fb.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationDividedPowerStructuresStatement
import Definitions.hex_43.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDividedPowersOnReductions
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfFil

theorem GlobalTheory.CompanionTheory.PerfFil.exists_dividedPowers_fil_pfil : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ),
    (∃ δ : DividedPowers (A.Fil n 1), R.IsPd (A.mkAcr n) (A.Fil0 1) δ) ∧
      ∃ δ : DividedPowers (A.PFil n), R.IsPd (A.mkAcr n) A.PFil0 δ := by sorry
