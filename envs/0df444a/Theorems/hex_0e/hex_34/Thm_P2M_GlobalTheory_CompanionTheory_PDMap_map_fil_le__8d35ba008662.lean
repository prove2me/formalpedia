-- Prove2me | Theorems.hex_0e.hex_34.Thm_P2M_GlobalTheory_CompanionTheory_PDMap_map_fil_le__8d35ba008662
-- name    : P2M_GlobalTheory_CompanionTheory_PDMap_map_fil_le__8d35ba008662
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:40.536599+00:00
-- url     : https://prove2.me/theorems/0e349961-39ae-5ad2-8f59-cae1d8154748
-- title:
--   P2 M Global Theory Companion Theory PDMap map fil le  8d35ba008662: P2 M Global Theory Companion Theory PDMap map fil le  8d35ba008662
-- statement:
--   The P2 M Global Theory Companion Theory PDMap map fil le  8d35ba008662 construction uses the P2 M Global Theory Companion Theory PDMap map fil le  8d35ba008662 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExtendedDividedPowers.lean#L36-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExtendedDividedPowers.lean#L36-L49

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_5d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PDMap
variable {B : Type} [CommRing B] {J : Ideal B}

theorem P2M_GlobalTheory_CompanionTheory_PDMap_map_fil_le__8d35ba008662 {C : Type} [CommRing C] {J' : Ideal C} (δ : DividedPowers J) (δ' : DividedPowers J')
    (f : B →+* C) (hf : IsDPMorphism δ δ' f) (N : ℕ) : (fil δ N).map f ≤ fil δ' N := by sorry

alias «GlobalTheory».«CompanionTheory».«PDMap».«map_fil_le'» := P2M_GlobalTheory_CompanionTheory_PDMap_map_fil_le__8d35ba008662
