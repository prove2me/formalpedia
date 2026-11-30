-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NatCoh.face_ch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:09:19.986904+00:00
-- url     : https://prove2.me/submissions/b7d2275c-6061-424e-8263-de48f8c2b573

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
namespace GlobalTheory.CompanionTheory.NatCoh
theorem _root_.solution {n : ℕ} (j : Fin (n + 2)) (c : Fin (n + 2) → ℕ) (hc : Monotone c) :
    face j (ch c hc) = ch (c ∘ j.succAbove) (hc.comp (Fin.strictMono_succAbove j).monotone) := rfl
end GlobalTheory.CompanionTheory.NatCoh
