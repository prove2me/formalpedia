-- Prove2me | Theorems.hex_1c.hex_5d.Thm_P2M_GlobalTheory_CompanionTheory_LiftFlat_flat_of_eval_Hom_etale_ee26c7f77801
-- name    : P2M_GlobalTheory_CompanionTheory_LiftFlat_flat_of_eval_Hom_etale_ee26c7f77801
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:51:40.436174+00:00
-- url     : https://prove2.me/theorems/1c5d2a99-2a45-53b8-9700-0306e420fc21
-- title:
--   P2 M Global Theory Companion Theory Lift Flat flat of eval Hom etale ee26c7f77801: P2 M Global Theory Companion Theory Lift Flat flat of eval Hom etale ee26c7f77801
-- statement:
--   The P2 M Global Theory Companion Theory Lift Flat flat of eval Hom etale ee26c7f77801 construction uses the P2 M Global Theory Companion Theory Lift Flat flat of eval Hom etale ee26c7f77801 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubMemSpanOfEtale.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubMemSpanOfEtale.lean#L10-L20

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_3a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleLiftingOfNilIdealStatement
import Definitions.hex_5a.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemSpanOfEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LiftFlat

theorem P2M_GlobalTheory_CompanionTheory_LiftFlat_flat_of_eval_Hom_etale_ee26c7f77801 {Λ D : Type} [CommRing Λ] [CommRing D] (i : Λ →+* D) {d : ℕ}
    (t : Fin d → D) (het : (MvPolynomial.eval₂Hom i t).Etale) : i.Flat := by sorry

alias «GlobalTheory».«CompanionTheory».«LiftFlat».«flat_of_eval₂Hom_etale» := P2M_GlobalTheory_CompanionTheory_LiftFlat_flat_of_eval_Hom_etale_ee26c7f77801
