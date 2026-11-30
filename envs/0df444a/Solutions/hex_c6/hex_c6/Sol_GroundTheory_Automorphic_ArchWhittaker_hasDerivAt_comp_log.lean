-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.hasDerivAt_comp_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:57:34.030135+00:00
-- url     : https://prove2.me/submissions/ed6187ea-3d02-442f-93ae-db2e71df83e4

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
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H} {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {F F' : ℝ → ℂ} {t₀ : ℝ} {y : ℝ} (hy : 0 < y)
    (hF : HasDerivAt F (F' t₀) t₀) (ht : t₀ = Real.log y / 2) :
    HasDerivAt (fun y => F (Real.log y / 2)) (F' t₀ / (2 * y)) y := by
  subst ht
  have hs : HasDerivAt (fun y : ℝ => Real.log y / 2) (y⁻¹ / 2) y :=
    (Real.hasDerivAt_log hy.ne').div_const 2
  have := hF.scomp y hs
  refine this.congr_deriv ?_
  rw [Complex.real_smul]
  push_cast
  field_simp
end GroundTheory.Automorphic.ArchWhittaker
