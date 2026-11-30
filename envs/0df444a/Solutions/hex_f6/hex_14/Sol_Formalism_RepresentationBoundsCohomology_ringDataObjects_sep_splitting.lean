-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.sep_splitting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:52:49.498283+00:00
-- url     : https://prove2.me/submissions/81a2c979-d555-4437-a50d-cd7d12da05b1

import Definitions.hex_53.hex_e4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_ChainFromPrimitiveData
import Definitions.hex_8f.hex_81.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SpacedProductLowerBound
import Definitions.hex_34.hex_ce.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_SplitExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
theorem _root_.solution {K : Type} [Field K] {X : Type} [Fintype X] (F : X → K[X])
    (hF : ∀ x, (F x).Separable) (L : Type) [Field L] [Algebra K L] [IsSplittingField K L (∏ x, F x)] :
    Algebra.IsSeparable K L := by
  classical
  rw [← separableClosure.eq_top_iff, eq_top_iff]
  intro z _
  have hz : z ∈ Algebra.adjoin K ((∏ x, F x).rootSet L) := by
    rw [Polynomial.IsSplittingField.adjoin_rootSet]
    exact Algebra.mem_top
  refine Algebra.adjoin_le (S := (separableClosure K L).toSubalgebra) ?_ hz
  intro α hα
  rw [Polynomial.mem_rootSet] at hα
  obtain ⟨-, hα0⟩ := hα
  rw [map_prod, Finset.prod_eq_zero_iff] at hα0
  obtain ⟨x, -, hx⟩ := hα0
  exact mem_separableClosure_iff.2 ((hF x).of_dvd (minpoly.dvd K α hx))
end Formalism.RepresentationBoundsCohomology.ringDataObjects
