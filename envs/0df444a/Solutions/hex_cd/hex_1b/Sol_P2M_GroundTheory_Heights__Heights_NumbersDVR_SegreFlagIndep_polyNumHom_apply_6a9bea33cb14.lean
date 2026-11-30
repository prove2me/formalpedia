-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNumHom_apply_6a9bea33cb14
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:48:03.504563+00:00
-- url     : https://prove2.me/submissions/8867ab54-60d9-4969-ba3c-e3ad44a6d5e3

import Mathlib
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_ba.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SegreFlagIndepHomogeneousImpliesGeneral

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
variable {F : Type*} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  (I : IFamily F ι) (V : Ideal (MRingOver F ι)) (n : ℕ)
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
theorem _root_.solution {r : ℕ} (deg : Fin r → K → ℤ) (Q : MvPolynomial (Fin r) ℤ) :
    polyNumHom I V n deg Q = polyNum I V n deg Q := rfl
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
