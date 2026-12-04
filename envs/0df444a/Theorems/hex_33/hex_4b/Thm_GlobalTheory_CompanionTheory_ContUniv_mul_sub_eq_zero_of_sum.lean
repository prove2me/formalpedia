-- Prove2me | Theorems.hex_33.hex_4b.Thm_GlobalTheory_CompanionTheory_ContUniv_mul_sub_eq_zero_of_sum
-- name    : GlobalTheory.CompanionTheory.ContUniv.mul_sub_eq_zero_of_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:58:34.282141+00:00
-- url     : https://prove2.me/theorems/334b0f1e-8ce9-5ecb-aee7-2f7086e9d064
-- title:
--   Cont Univ: mul sub eq zero of sum
-- statement:
--   The Cont Univ construction uses the mul sub eq zero of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulSubEqZeroOfSum.lean#L137-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulSubEqZeroOfSum.lean#L137-L143

import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_3d.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantToZModPow
import Definitions.hex_6b.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulSubEqZeroOfSum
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.ContUniv.mul_sub_eq_zero_of_sum {R I : Type} [CommRing R] [Fintype I] [DecidableEq I] {a b : I → R}
    (hi : ∀ i, a i * a i = a i) (ho : ∀ i j, i ≠ j → a i * a j = 0) {x : R}
    (hx : x = ∑ i, a i * b i) (i : I) : a i * (x - b i) = 0 := by sorry
