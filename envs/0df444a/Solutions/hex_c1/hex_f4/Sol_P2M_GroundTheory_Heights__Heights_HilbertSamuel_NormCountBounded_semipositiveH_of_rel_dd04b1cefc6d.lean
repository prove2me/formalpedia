-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_semipositiveH_of_rel_dd04b1cefc6d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:33:51.716818+00:00
-- url     : https://prove2.me/submissions/781f6855-6bab-46dc-904a-cec8ffd558dc

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e1.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalCoordinates
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.NormCountBounded
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.NormCountBounded
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {P0 P : Ideal (MRing ι)} {A : HermLine ι} (hle : P0 ≤ P) (h : IsSemipositiveRel P0 P A) :
    IsSemipositiveH P A :=
  ⟨h.1, fun z hz w hw => h.2 z hz w fun f hf => hw f (hle hf)⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.NormCountBounded
