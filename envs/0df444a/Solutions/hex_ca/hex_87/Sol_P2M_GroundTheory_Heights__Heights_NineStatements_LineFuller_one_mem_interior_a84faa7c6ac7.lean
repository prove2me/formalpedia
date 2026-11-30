-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_LineFuller_one_mem_interior_a84faa7c6ac7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:44:49.839542+00:00
-- url     : https://prove2.me/submissions/b437d9fc-56e4-4e85-b813-a0a8cf71d23d

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_ef.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_HodgeLength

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
open GroundTheory.Heights₂.Heights.NineStatements.LineFuller
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
namespace GroundTheory.Heights₂.Heights.NineStatements.LineFuller
theorem _root_.solution :
    (fun _ => 1 : (Σ _ : Unit, Fin 2) → ℂ) ∈
      mcPts (mCoordIdeal (lineFuller II hII).y) \ (lineFuller II hII).Bd :=
  ⟨Line.mem_mcPts_line.2 ⟨0, one_ne_zero⟩, Set.notMem_empty _⟩
end GroundTheory.Heights₂.Heights.NineStatements.LineFuller
