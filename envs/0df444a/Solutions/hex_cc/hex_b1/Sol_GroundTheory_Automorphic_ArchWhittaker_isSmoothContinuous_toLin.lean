-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.isSmoothContinuous_toLin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:20:31.530292+00:00
-- url     : https://prove2.me/submissions/892708b0-b17b-49f3-af63-21f9933e182e

import Mathlib
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Definitions.hex_ca.hex_38.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Uniqueness
import Theorems.hex_03.hex_73.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isSmoothContinuous_of_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution (l : hGL2.SmoothFrechet (πσ σ) →L[ℂ] ℂ) :
    hGL2.IsSmoothContinuous (πσ σ) (toLin l) := by
  obtain ⟨s, C, h⟩ := hGL2.isSmoothContinuous_of_continuous (πσ σ) l
  exact ⟨s, C, h⟩
end GroundTheory.Automorphic.ArchWhittaker
