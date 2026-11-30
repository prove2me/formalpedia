-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_congr_ratDiv_dae4fa60cdfb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:40:39.693394+00:00
-- url     : https://prove2.me/submissions/abb2206c-3399-49f9-9c91-4409d2db7e72

import Mathlib
import Definitions.hex_fd.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCut
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial GenericProjClosureDivisor
noncomputable section
variable {K : Type} [DecidableEq K] {ι : K → Type} {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O]
variable [Fintype K] [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution {P : Ideal (MRing ι O)} {r : ℕ} {z z' : Fin r → K → ℤ}
    {F G F' G' : Fin r → MRing ι O} (h : ∀ i, ratDiv P (F i) (G i) = ratDiv P (F' i) (G' i))
    (Gs : Fin r → MvPolynomial (Fin r ⊕ Fin r) ℤ) (Q : List (K → ℤ)) :
    pairNum P z z' F G Gs Q = pairNum P z z' F' G' Gs Q := by
  unfold pairNum
  simp only [h]
end GroundTheory.Heights₂.Heights.NumbersDVR
