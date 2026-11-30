-- Prove2me | solution 1 for CrystallineSemistableComparison.catH_pull_eq_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:08:07.92166+00:00
-- url     : https://prove2.me/submissions/412c9bc8-edb0-4684-b82f-b77420299a02

import Mathlib
import Definitions.hex_c8.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HarishChandraFormulaStatement
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId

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
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory.LogCris
open CrystallineSemistableComparison
namespace CrystallineSemistableComparison
theorem _root_.solution {R : Type} [CommRing R] {C : Type*} [Category C] {F : C ⥤ ModuleCat.{0} R}
    (m : GlobalTheory.CatH.Mor F F (RingHom.id R)) (hG : m.G = 𝟭 C) (hτ : ∀ T x, HEq (m.τ T x) x) (n : ℕ) :
    m.pull n = LinearMap.id := by
  obtain ⟨G, τ, nat⟩ := m
  subst hG
  have e : ∀ T x, τ T x = x := fun T x => eq_of_heq (hτ T x)
  apply LinearMap.ext
  intro c
  induction c using Submodule.Quotient.induction_on with
  | H z =>
    change Submodule.mapQ _ _ _ _ (Submodule.Quotient.mk z) = Submodule.Quotient.mk z
    rw [Submodule.mapQ_apply]
    congr 1
    apply Subtype.ext
    funext s
    exact e _ _
end CrystallineSemistableComparison
