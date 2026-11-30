-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_ringHom_aeval_eq_eval_7ca34cc89bd8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:15:44.993793+00:00
-- url     : https://prove2.me/submissions/084cb2f0-faaa-4f70-b642-fb6acd4e4b1d

import Mathlib
import Definitions.hex_95.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormDehomRoots
import Definitions.hex_7a.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFormsGeneric
import Definitions.hex_50.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullSectionIntegral
import Definitions.hex_34.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCharpolyRootLift
import Definitions.hex_2b.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFibreNormDehomRoots

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormDehomRoots
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K] [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormDehomRoots
theorem _root_.solution {A A' σ : Type*} [CommRing A] [CommRing A'] [Algebra ℤ A] (φ : A →+* A')
    (x : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval x f) = eval (fun p => φ (x p)) (map (Int.castRingHom A') f) := by
  rw [eval_map, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _
end GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormDehomRoots
