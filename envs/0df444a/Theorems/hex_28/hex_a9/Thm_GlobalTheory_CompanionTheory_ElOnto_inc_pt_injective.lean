-- Prove2me | Theorems.hex_28.hex_a9.Thm_GlobalTheory_CompanionTheory_ElOnto_inc_pt_injective
-- name    : GlobalTheory.CompanionTheory.ElOnto.inc_pt_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:54:04.987013+00:00
-- url     : https://prove2.me/theorems/28a96dbc-cc2f-51be-b918-078c90af2ca7
-- title:
--   El Onto: inc pt injective
-- statement:
--   The El Onto construction uses the inc pt injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IncPtInjective.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IncPtInjective.lean#L24-L30

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_09.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IncPtInjective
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ElOnto
variable {l : ℕ} [Fact l.Prime]
variable {O : Type} [CommRing O]

theorem GlobalTheory.CompanionTheory.ElOnto.inc_pt_injective {F : Fn O} (κ : O →+* OC l) (V : F.Sub) (A : PAlg l) :
    Function.Injective ((V.inc.pt κ).app A) := by sorry
