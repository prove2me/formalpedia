-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxff.term_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:28:05.145291+00:00
-- url     : https://prove2.me/submissions/4a241cdc-f7ea-4f6a-9a15-4f46346f83a5

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_f8.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexPairingSign
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Theorems.hex_8b.hex_8a.Thm_GlobalTheory_CatH_DSq_term_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxff
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH
namespace CrystallineSemistableComparison.Auxff
theorem _root_.solution {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R) {n : ℕ}
    (s : ComposableArrows C n) (f : Cn F n) (g : Fin (n + 1) → Fin (n + 1)) (hg : Monotone g) (e : ∀ t, (g t : ℕ) = t) :
    term F s f g hg = f s := by
  rw [term_congr F s f hg monotone_id (funext fun t => Fin.ext (e t))]
  show (F.map (s.map (𝟙 _))).hom (f s) = f s
  simp
end CrystallineSemistableComparison.Auxff
