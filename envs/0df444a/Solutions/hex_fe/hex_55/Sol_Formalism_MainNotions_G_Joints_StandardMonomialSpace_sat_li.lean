-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.sat_li
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:53:31.454047+00:00
-- url     : https://prove2.me/submissions/dd0a058f-a575-4f0b-b501-5ce25c2d1cec

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution {R M ι : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] (v : ι → M)
    (hv : LinearIndependent R v) (s : Set ι) (f : M) (hf : f ∈ Submodule.span R (Set.range v)) (a : R) (ha : a ≠ 0)
    (haf : a • f ∈ Submodule.span R (v '' s)) : f ∈ Submodule.span R (v '' s) := by
  rw [← Finsupp.range_linearCombination] at hf
  obtain ⟨c, rfl⟩ := hf
  obtain ⟨l, hl, hle⟩ := (Finsupp.mem_span_image_iff_linearCombination R).mp haf
  have hlc : l = a • c := hv (by rw [hle, map_smul])
  refine (Finsupp.mem_span_image_iff_linearCombination R).mpr ⟨c, ?_, rfl⟩
  rw [Finsupp.mem_supported] at hl ⊢
  intro x hx
  apply hl
  have hx' : c x ≠ 0 := Finsupp.mem_support_iff.mp hx
  rw [Finset.mem_coe, Finsupp.mem_support_iff, hlc, Finsupp.smul_apply, smul_eq_mul]
  exact mul_ne_zero ha hx'
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
