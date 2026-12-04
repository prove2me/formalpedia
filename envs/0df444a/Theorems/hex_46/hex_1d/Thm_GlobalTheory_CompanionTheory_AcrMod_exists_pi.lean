-- Prove2me | Theorems.hex_46.hex_1d.Thm_GlobalTheory_CompanionTheory_AcrMod_exists_pi
-- name    : GlobalTheory.CompanionTheory.AcrMod.exists_pi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:16:43.714385+00:00
-- url     : https://prove2.me/theorems/461d52be-d1c3-565f-ae50-e7b5abc44167
-- title:
--   Acr Mod: exists pi
-- statement:
--   The Acr Mod construction uses the exists pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodRingBaseChangeFromUniversal.lean#L41-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodRingBaseChangeFromUniversal.lean#L41-L66

import Mathlib
import Definitions.hex_5d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AcrMod
variable {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ)

theorem GlobalTheory.CompanionTheory.AcrMod.exists_pi : ∃ π : A.A →+* A.Acr n ⧸ A.PFil n,
    (∀ a, π a = Ideal.Quotient.mk _ (A.toAcr n (WittVector.teichmuller l a))) ∧ Function.Surjective π ∧
      π A.pi = 0 ∧ (n ≠ 0 → RingHom.ker π = Ideal.span {A.pi}) := by sorry
