-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_frameFibreCount_mono_1f4eb25a7886
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:02:17.47507+00:00
-- url     : https://prove2.me/submissions/e13d77c5-ca69-471e-81ea-712448c59a4e

import Mathlib
import Definitions.hex_34.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLocalGraphMass
import Definitions.hex_e2.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StFramePlaneGraph
import Definitions.hex_1f.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMassBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    (I : Finset (Fin n)) {S T : Set (EuclideanSpace ℂ (Fin n))} (h : S ⊆ T) (x : I → ℂ) :
    frameFibreCount b I S x ≤ frameFibreCount b I T x := by
  unfold frameFibreCount
  exact ENat.toENNReal_mono (Set.encard_le_encard fun z hz => ⟨h hz.1, hz.2⟩)
end GroundTheory.Heights₂.Heights
