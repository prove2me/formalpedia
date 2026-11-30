-- Prove2me | solution 1 for GroundTheory.Global.isFundamentalDomain_of_existsUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:43:39.088453+00:00
-- url     : https://prove2.me/submissions/e4d5a847-73c7-47bb-a747-f0439076b696

import Mathlib
import Definitions.hex_3c.hex_7b.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaSplit
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution {S : Set (normOneSubgroup K)} (hS : MeasurableSet S)
    (h : ∀ u, ∃! ξ : Kˣ, u * diagonalToNormOne K ξ ∈ S) (μ : Measure (normOneSubgroup K)) :
    IsFundamentalDomain (diagonalNormOne K).op S μ := by
  refine IsFundamentalDomain.mk' hS.nullMeasurableSet fun u ↦ ?_
  let e : Kˣ ≃ (diagonalNormOne K).op :=
    (diagonalNormOneEquiv K).trans (diagonalNormOne K).equivOp
  have he : ∀ ξ : Kˣ, e ξ • u = u * diagonalToNormOne K ξ := fun _ ↦ rfl
  obtain ⟨ξ, hξ, huniq⟩ := h u
  refine ⟨e ξ, ?_, fun γ hγ ↦ ?_⟩
  · show e ξ • u ∈ S
    rw [he]
    exact hξ
  change γ • u ∈ S at hγ
  rw [← e.apply_symm_apply γ, he] at hγ
  rw [← e.apply_symm_apply γ, huniq _ hγ]
end GroundTheory.Global
