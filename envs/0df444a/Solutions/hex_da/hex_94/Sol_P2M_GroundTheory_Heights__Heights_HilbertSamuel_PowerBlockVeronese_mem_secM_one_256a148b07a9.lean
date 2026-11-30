-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_mem_secM_one_256a148b07a9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:09:57.124135+00:00
-- url     : https://prove2.me/submissions/fb4747c3-da2c-4c4c-b6ec-b6e0a666daa6

import Mathlib
import Definitions.hex_5e.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockVeronese
import Definitions.hex_6d.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockVeronese
import Theorems.hex_a5.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_X_ea0bbc06efc1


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
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable [DecidableEq K]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
theorem _root_.solution {y : (Σ k, ι k) → Ω} {N : ℕ} (v : Fin N → Ω) (t : Fin N) :
    v t ∈ secM (addBlock y v) (blockDeg (none : Option K) 1) := by
  rw [secM, Submodule.mem_toAddSubgroup]
  refine Submodule.subset_span ⟨X ⟨none, t⟩, ?_, ?_⟩
  · exact ProjLine.isMultiHomog_X (ι := addIdx ι N) (⟨none, t⟩ : Σ k, addIdx ι N k)
  · rw [aeval_X]
    rfl
end GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
