-- Prove2me | solution 1 for GlobalTheory.Published.EssSquareIntegrableSegments.isSqIntCoeff_of_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:24:07.416868+00:00
-- url     : https://prove2.me/submissions/d7bf296c-4924-4b01-b89e-5ae41d4f3243

import Mathlib
import Definitions.hex_4e.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsTemperedCoeff
import Definitions.hex_0f.hex_43.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__EssSquareIntegrableSegments_494181717effd488
import Theorems.hex_9e.hex_0d.Thm_GlobalTheory_Published_EssSquareIntegrableSegments_subsingleton_adGL_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.EssSquareIntegrableSegments
open MeasureTheory
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.Published.EssSquareIntegrableSegments
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin 1) k) V}
    (h : ∀ g v, π g v = v) : IsSqIntCoeff π := by
  intro _ _ μ hμ v l _
  have := subsingleton_adGL_one (k := k)
  have : IsFiniteMeasure μ := ⟨(Set.toFinite _).isCompact.measure_lt_top⟩
  exact ⟨fun _ => ‖l v‖, fun g => by rw [h], memLp_const _⟩
end GlobalTheory.Published.EssSquareIntegrableSegments
