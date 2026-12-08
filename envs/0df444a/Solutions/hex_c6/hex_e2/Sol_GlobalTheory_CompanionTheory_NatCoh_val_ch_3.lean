-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.NatCoh.val_ch
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:00:24.72246+00:00
-- url     : https://prove2.me/submissions/37bb468a-bd32-4afa-a57f-092aa38a83f8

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
theorem solution {n : ℕ} (c : Fin (n + 1) → ℕ) (hc : Monotone c) {i j : Fin (n + 1)} (φ : i ⟶ j) :
    val ((ch c hc).map φ) = c j - c i := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold val; try unfold map; first | rfl | simp_all | ring | omega | grind | aesop)
