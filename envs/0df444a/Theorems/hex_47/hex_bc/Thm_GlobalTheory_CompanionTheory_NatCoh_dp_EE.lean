-- Prove2me | Theorems.hex_47.hex_bc.Thm_GlobalTheory_CompanionTheory_NatCoh_dp_EE
-- name    : GlobalTheory.CompanionTheory.NatCoh.dp_EE
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:07:51.522017+00:00
-- url     : https://prove2.me/theorems/47bc66c1-c76c-5791-995d-41af1ac69ce1
-- title:
--   Nat Coh: dp EE
-- statement:
--   The Nat Coh construction uses the dp EE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L267-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L267-L274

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

theorem GlobalTheory.CompanionTheory.NatCoh.dp_EE {p : ℕ} (φ : Ch (p + 1) → Vv N) (a b : ℕ) (m : Ch p) :
    dp N φ (E b (E a m)) = dp N (fun x => φ (E b x)) (E a m) + (-1 : ℤ) ^ (p + 1) • φ (E (a + b) m) := by sorry
