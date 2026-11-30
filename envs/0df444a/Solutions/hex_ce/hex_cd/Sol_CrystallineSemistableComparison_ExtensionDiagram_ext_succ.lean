-- Prove2me | solution 1 for CrystallineSemistableComparison.ExtensionDiagram.ext_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:52:25.894663+00:00
-- url     : https://prove2.me/submissions/06b8a9d8-d8a4-42e8-96ba-f307a19dce11

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_ba.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDesc
import Theorems.hex_99.hex_73.Thm_CrystallineSemistableComparison_ExtensionDiagram_mk_congr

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
theorem _root_.solution {q n : ℕ} (f : Cn (elF (cech p (n + 1)) F) q) (s : ComposableArrows (cech p (n + 1)).Elements q) (i : Fin (n + 2)) :
    @Eq (F.obj (s.obj (Fin.last q)).1) (f (ext p hp s ⋙ CategoryOfElements.map (cechMap p i.succ.succAbove)))
      (f (ext p hp (s ⋙ CategoryOfElements.map (cechMap p i.succAbove)))) := by
  refine mk_congr F f (s ⋙ CategoryOfElements.π _)
    (y := fun k => (cechMap p i.succ.succAbove).app _ (extY p hp s k))
    (y' := fun k => extY p hp (s ⋙ CategoryOfElements.map (cechMap p i.succAbove)) k) _ _ (funext fun k => Subtype.ext (funext fun j => ?_))
  refine Fin.cases ?_ (fun j => ?_) j
  · change (extY p hp s k).1 (i.succ.succAbove 0) = _
    rw [Fin.succ_succAbove_zero]
    exact congrArg (fun e => lft p hp (s ⋙ CategoryOfElements.π _) e k) ((s.obj 0).2.2 _ _)
  · change (extY p hp s k).1 (i.succ.succAbove j.succ) = _
    rw [Fin.succ_succAbove_succ]
    rfl
end CrystallineSemistableComparison.ExtensionDiagram
