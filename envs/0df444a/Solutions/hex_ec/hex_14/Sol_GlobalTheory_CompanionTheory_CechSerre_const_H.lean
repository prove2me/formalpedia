-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechSerre.const_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:08:35.620066+00:00
-- url     : https://prove2.me/submissions/c39e4582-65d6-46c8-a1a2-1f61ca5fc566

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Theorems.hex_28.hex_2e.Thm_CrystallineSemistableComparison_P_mapH_bij


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
namespace GlobalTheory.CompanionTheory.CechSerre
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R) (n : ℕ), Nonempty (CH.H F n ≃ₗ[R] CH.H (CH.elF ((Functor.const C).obj PUnit.{1}) F) n) := by
  intro R _ C _ F n
  let E : C ⥤ Type := (Functor.const C).obj PUnit.{1}
  let G : C ⥤ E.Elements :=
    { obj := fun T => ⟨T, PUnit.unit⟩
      map := fun φ => ⟨φ, rfl⟩ }
  let m : CH.Mor F (CH.elF E F) (RingHom.id R) := CH.Mor.restrict F (CategoryOfElements.π E)
  have hb : ∀ k, Function.Bijective (m.hom.f k) := by
    intro k
    constructor
    · intro x y h
      funext c
      exact congrFun h (c ⋙ G)
    · intro y
      exact ⟨fun c => y (c ⋙ G), funext fun s => rfl⟩
  exact ⟨LinearEquiv.ofBijective (m.hom.mapH n) (P.mapH_bij m.hom hb n)⟩
end GlobalTheory.CompanionTheory.CechSerre
