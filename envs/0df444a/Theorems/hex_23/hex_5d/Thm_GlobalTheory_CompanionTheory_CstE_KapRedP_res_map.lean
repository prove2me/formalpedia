-- Prove2me | Theorems.hex_23.hex_5d.Thm_GlobalTheory_CompanionTheory_CstE_KapRedP_res_map
-- name    : GlobalTheory.CompanionTheory.CstE.KapRedP.res_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:27:28.495197+00:00
-- url     : https://prove2.me/theorems/235d904a-ca09-5f45-a6d6-4e7738f71ce3
-- title:
--   Kap Red P: res map
-- statement:
--   The Kap Red P construction uses the res map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapNsmulTwGen.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapNsmulTwGen.lean#L15-L18

import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_c6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapNsmulTwGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CstE GlobalTheory.CompanionTheory.CstE.KapRedP

theorem GlobalTheory.CompanionTheory.CstE.KapRedP.res_map {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (x : Sec F U) :
    Sec.res g (Sec.map φ x) = Sec.map φ (Sec.res g x) := by sorry
