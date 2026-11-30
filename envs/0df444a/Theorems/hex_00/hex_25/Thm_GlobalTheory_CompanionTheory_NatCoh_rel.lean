-- Prove2me | Theorems.hex_00.hex_25.Thm_GlobalTheory_CompanionTheory_NatCoh_rel
-- name    : GlobalTheory.CompanionTheory.NatCoh.rel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:07:49.223434+00:00
-- url     : https://prove2.me/theorems/0025effc-bbe9-57ca-bec5-aac66e9cf21d
-- title:
--   Nat Coh: rel
-- statement:
--   The Nat Coh construction uses the rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L283-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L283-L286

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' v u v' u' v'' u''
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NatCoh
variable {R : Type} [CommRing R] (N : Mn ⥤ ModuleCat.{w} R)

theorem GlobalTheory.CompanionTheory.NatCoh.rel {p : ℕ} (f : Ch (p + 1) → Vv N) (hf : d N (p + 1) (f : Cn N (p + 1)) = 0) (a b : ℕ) (m : Ch p) :
    dp N (fun x => f (E b x)) (E a m) + (-1 : ℤ) ^ (p + 1) • f (E (a + b) m) +
      (-1 : ℤ) ^ (p + 2) • gp N b (f (E a m)) = 0 := by sorry
