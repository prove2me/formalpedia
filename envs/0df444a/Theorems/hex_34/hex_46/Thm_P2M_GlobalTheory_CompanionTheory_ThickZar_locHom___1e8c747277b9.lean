-- Prove2me | Theorems.hex_34.hex_46.Thm_P2M_GlobalTheory_CompanionTheory_ThickZar_locHom___1e8c747277b9
-- name    : P2M_GlobalTheory_CompanionTheory_ThickZar_locHom___1e8c747277b9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:00:38.617117+00:00
-- url     : https://prove2.me/theorems/3446ee5c-8255-59f3-9fba-9e307133509d
-- title:
--   P2 M Global Theory Companion Theory Thick Zar loc Hom   1e8c747277b9: P2 M Global Theory Companion Theory Thick Zar loc Hom   1e8c747277b9
-- statement:
--   The P2 M Global Theory Companion Theory Thick Zar loc Hom   1e8c747277b9 construction uses the P2 M Global Theory Companion Theory Thick Zar loc Hom   1e8c747277b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CrystallineSiteZariskiCoveredByAtlas.lean#L117-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CrystallineSiteZariskiCoveredByAtlas.lean#L117-L118

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_14.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDpOfCompOnGens
import Definitions.hex_5d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThickZar
variable {O : Type} [CommRing O] {F : Fn O} {b : Base} {ht : b.t = 1} {κ : O →+* b.R ⧸ b.I}

theorem P2M_GlobalTheory_CompanionTheory_ThickZar_locHom___1e8c747277b9 (T : Thick (F.cr b ht κ)) (a : T.B) :
    (locHom T a).φ = algebraMap T.B (Localization.Away a) := by sorry

alias «GlobalTheory».«CompanionTheory».«ThickZar».«locHom_φ» := P2M_GlobalTheory_CompanionTheory_ThickZar_locHom___1e8c747277b9
