-- Prove2me | Theorems.hex_35.hex_ba.Thm_GlobalTheory_CompanionTheory_IdemObj_mapAcr_surjective
-- name    : GlobalTheory.CompanionTheory.IdemObj.mapAcr_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:57:02.927011+00:00
-- url     : https://prove2.me/theorems/35babf9c-b3c0-5ff8-915e-f069544c6c67
-- title:
--   Idem Obj: map Acr surjective
-- statement:
--   The Idem Obj construction uses the map Acr surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLocalizationUniversal.lean#L211-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLocalizationUniversal.lean#L211-L215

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

theorem GlobalTheory.CompanionTheory.IdemObj.mapAcr_surjective (f : A ⟶ B) (hs : Function.Surjective (Hom.f f)) (n : ℕ) :
    Function.Surjective (mapAcr f n) := by sorry
