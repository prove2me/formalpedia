-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_segreVec_update_3762d61b9f62
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:19:23.746857+00:00
-- url     : https://prove2.me/submissions/bccd1a07-0cd8-4214-a271-91c14c1dd1d8

import Mathlib
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitLine
import Definitions.hex_69.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinBirationalJoin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (chartRing)
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (joinCoord fnField)
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] {ι : K → Type} {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type}
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace BirationalJoin
theorem _root_.solution [DecidableEq K] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (k : K)
    (i : ι k) :
    segreVec y (Function.update c k i) = y ⟨k, i⟩ * ∏ l ∈ Finset.univ \ {k}, y ⟨l, c l⟩ := by
  unfold segreVec
  have hf : (fun l => y ⟨l, Function.update c k i l⟩) =
      Function.update (fun l => y ⟨l, c l⟩) k (y ⟨k, i⟩) := by
    funext l
    by_cases hl : l = k
    · subst hl
      simp
    · simp [Function.update_of_ne hl]
  rw [hf, Finset.prod_update_of_mem (Finset.mem_univ k)]
end BirationalJoin
end GroundTheory.Heights₂.Heights.NumbersDVR
