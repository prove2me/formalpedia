-- Prove2me | Theorems.hex_16.hex_44.Thm_GlobalTheory_CompanionTheory_IdemObj_acrisZero_surjective_of_surjective
-- name    : GlobalTheory.CompanionTheory.IdemObj.acrisZero_surjective_of_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:24:16.240575+00:00
-- url     : https://prove2.me/theorems/16443447-238b-589f-b00b-5388017a16ac
-- title:
--   Idem Obj: acris Zero surjective of surjective
-- statement:
--   The Idem Obj construction uses the acris Zero surjective of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLocalizationUniversal.lean#L187-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLocalizationUniversal.lean#L187-L209

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_10.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalizationUniversal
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IdemObj
variable {l : ℕ} [Fact l.Prime]
variable {A B : PAlg l}

theorem GlobalTheory.CompanionTheory.IdemObj.acrisZero_surjective_of_surjective (f : A ⟶ B) (hs : Function.Surjective (Hom.f f)) :
    Function.Surjective (pdOk_hom f).acr0 := by sorry
