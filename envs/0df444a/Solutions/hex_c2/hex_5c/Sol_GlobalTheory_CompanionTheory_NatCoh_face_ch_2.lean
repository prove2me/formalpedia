-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.NatCoh.face_ch
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:03:33.431294+00:00
-- url     : https://prove2.me/submissions/0181306a-710d-4b13-ba73-2f7d8eea2048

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
theorem solution {n : ℕ} (j : Fin (n + 2)) (c : Fin (n + 2) → ℕ) (hc : Monotone c) :
    face j (ch c hc) = ch (c ∘ j.succAbove) (hc.comp (Fin.strictMono_succAbove j).monotone) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
