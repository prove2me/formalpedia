-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mul_mem_of_mem_sup_22b44c07e7d6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:00:24.053131+00:00
-- url     : https://prove2.me/submissions/94c9487f-9ccc-4f79-9948-c2e7f54568c1

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphHorizontal
namespace GroundTheory.Heights₂.Heights.StackedGraphHorizontal
theorem _root_.solution {A : Type*} [CommRing A] {I : Ideal A} {g s : A} (hsg : s * g ∈ I) :
    ∀ x ∈ I ⊔ Ideal.span {g}, s * x ∈ I := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  rw [mul_add, show s * (r * g) = r * (s * g) by ring]
  exact I.add_mem (I.mul_mem_left s hy) (I.mul_mem_left r hsg)
end GroundTheory.Heights₂.Heights.StackedGraphHorizontal
