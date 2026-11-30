-- Prove2me | solution 1 for CrystallineSemistableComparison.ExtensionDiagram.dh_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:46:27.662842+00:00
-- url     : https://prove2.me/submissions/3508005e-2852-480d-8a2e-0c24c9b7ce64

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_ba.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDesc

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
open CrystallineSemistableComparison CrystallineSemistableComparison.ExtensionDiagram
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
variable {E' E : C ⥤ Type t} (p : E' ⟶ E) (hp : ∀ T, Function.Surjective (p.app T))
variable (F : C ⥤ ModuleCat.{w} R)
namespace CrystallineSemistableComparison.ExtensionDiagram
theorem _root_.solution {q n : ℕ} (f : Cn (elF (cech p n) F) q) (s : ComposableArrows (cech p (n + 1)).Elements q) :
    @Eq (F.obj (s.obj (Fin.last q)).1) ((cechCos p F).dcx.dh n q f s)
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • f (s ⋙ CategoryOfElements.map (cechMap p i.succAbove))) := by
  have := congrFun (Cos.d_apply ((cechCos p F).cos q) n f) s
  rw [Finset.sum_apply] at this
  exact this
end CrystallineSemistableComparison.ExtensionDiagram
