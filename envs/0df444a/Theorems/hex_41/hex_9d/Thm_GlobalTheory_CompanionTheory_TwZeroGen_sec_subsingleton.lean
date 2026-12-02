-- Prove2me | Theorems.hex_41.hex_9d.Thm_GlobalTheory_CompanionTheory_TwZeroGen_sec_subsingleton
-- name    : GlobalTheory.CompanionTheory.TwZeroGen.sec_subsingleton
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:27:20.684777+00:00
-- url     : https://prove2.me/theorems/419da382-7185-5a16-8349-bc52977c6b47
-- title:
--   Tw Zero Gen: sec subsingleton
-- statement:
--   The Tw Zero Gen construction uses the sec subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecSubsingleton.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecSubsingleton.lean#L8-L15

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_07.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSubsingleton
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwZeroGen

theorem GlobalTheory.CompanionTheory.TwZeroGen.sec_subsingleton (hLc : LcCover) (V : Scheme.{0}) [IsEmpty V] {R : Type} [CommRing R] (G : Shv R) :
    Subsingleton (Sec G V) := by sorry
