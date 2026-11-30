-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.lT_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:05:42.182983+00:00
-- url     : https://prove2.me/submissions/f0dbb0ce-7476-4524-b9b9-8195c6d994e1

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog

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
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)
variable (l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ)
variable {σ l}
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {x : H} (hx : IsSm σ x) : lT σ l x = l ⟨x, hx⟩ := by
  rw [lT, dif_pos hx]
end GroundTheory.Automorphic.ArchWhittaker
