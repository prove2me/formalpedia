-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.suppProj_mem_supported
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:29:50.07325+00:00
-- url     : https://prove2.me/submissions/57872609-37db-42c9-8501-35930e5b2510

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_5b.hex_16.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_suppProj_support_subset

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
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (R : Type) [CommRing R] {σ : Type} (s : Set (σ →₀ ℕ)) (A : MvPolynomial σ R)
    (v : Set σ) (hA : A ∈ supported R v) : suppProj R s A ∈ supported R v := by
  rw [MvPolynomial.mem_supported] at hA ⊢
  intro i hi
  rw [Finset.mem_coe, MvPolynomial.mem_vars] at hi
  obtain ⟨d, hd, hid⟩ := hi
  exact hA (by rw [Finset.mem_coe, MvPolynomial.mem_vars]; exact ⟨d, suppProj_support_subset R s A hd, hid⟩)
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
