-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_oldPart_mem_ccc8b778db3d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:30:12.72704+00:00
-- url     : https://prove2.me/submissions/7ab7b47c-8abf-43ce-9c8d-881dbdf58b3c

import Mathlib
import Definitions.hex_5f.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockPointNorm
import Definitions.hex_25.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionPointValue
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_a4.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockPointNorm
import Theorems.hex_f9.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_eval_map_int_617fcffc4a81
import Theorems.hex_10.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_rename_mem_de9318321d61
import Theorems.hex_0a.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_aeval_rename_old_34200f1a7278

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockPointNorm
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockPointNorm
theorem _root_.solution {y : (Σ k, ι k) → Ω} {N : ℕ} {v : Fin N → Ω} {z : (Σ k, addIdx ι N k) → ℂ}
    (hz : z ∈ mcPts (mCoordIdeal (addBlock y v))) : basePart₂ z ∈ mcPts (mCoordIdeal y) := by
  refine ⟨fun k => hz.1 (some k), fun f hf => ?_⟩
  have := hz.2 _ (pn_rename_mem v hf)
  rw [pn_eval_map_int, pn_aeval_rename_old] at this
  rw [pn_eval_map_int]
  exact this
end GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockPointNorm
