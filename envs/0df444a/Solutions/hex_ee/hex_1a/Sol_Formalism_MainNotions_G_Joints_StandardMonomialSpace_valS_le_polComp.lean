-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.valS_le_polComp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:32:56.19434+00:00
-- url     : https://prove2.me/submissions/a9f3b025-762e-4a3a-8f47-2d986bc3ee61

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_21.hex_9f.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_sDegs_polComp_subset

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
theorem _root_.solution {R : Type} [CommRing R] {ι : Type} {n : ℕ} [NeZero n] (LL : Letters ι) (S : Set ι)
    (d : ι → ℕ) (A : MvPolynomial (ι × Fin n) R) : valS LL S A ≤ valS LL S (polComp R n d A) := by
  unfold valS
  exact Finset.inf_mono (sDegs_polComp_subset LL S (lastIdx n) d A)
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
