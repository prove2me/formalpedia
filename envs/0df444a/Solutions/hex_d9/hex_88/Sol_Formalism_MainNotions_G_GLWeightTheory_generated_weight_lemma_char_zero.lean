-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.generated_weight_lemma_char_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:35:08.189209+00:00
-- url     : https://prove2.me/submissions/d0ce335b-9c35-4f5e-9dc1-91e0727a8bde

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators
import Theorems.hex_a2.hex_3d.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_component_weight_mem
import Theorems.hex_e0.hex_bc.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_type_of_isotypic_projections

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hV1 : ValuationsAdditive D) (hCR : StableSubspaceCompleteReducibility) (hHW : HighestWeightModuleWeightBounds) (hRel : PolynomialOperatorsGLRelations) (hWt : MonomialsAreWeightVectors)
    (hFin : PolynomialLocallyFinite) (hDP : DividedPowerFormulaCharZero) (hBin : BinomialFormulaCharZero) : ShaLengthVersionTwo D := by
  intro R _ _ ι _ LL n _ S e he
  obtain ⟨_, _, _, _, h5, h6⟩ := hV1 R ι LL n S
  refine ⟨fun G th => ?_, fun G M => ?_⟩
  · rw [h5 G th]
    constructor
    · intro h mu hne
      exact h mu (isotypic_component_weight_mem LL S hCR hRel hWt hFin hDP hBin e he G mu hne)
    · intro h
      exact weight_type_of_isotypic_projections LL S hCR hHW hRel hWt hFin hDP hBin e he G (fun ν => th ≤ ν (lastIdx n))
        (fun mu ν h1 h2 _ => le_trans h1 h2) h
  · rw [h6 G M]
    constructor
    · intro h mu hne
      exact h mu (isotypic_component_weight_mem LL S hCR hRel hWt hFin hDP hBin e he G mu hne)
    · intro h
      exact weight_type_of_isotypic_projections LL S hCR hHW hRel hWt hFin hDP hBin e he G (fun ν => ν 0 ≤ M)
        (fun mu ν h1 _ h3 => le_trans h3 h1) h
end Formalism.MainNotions.G.GLWeightTheory
