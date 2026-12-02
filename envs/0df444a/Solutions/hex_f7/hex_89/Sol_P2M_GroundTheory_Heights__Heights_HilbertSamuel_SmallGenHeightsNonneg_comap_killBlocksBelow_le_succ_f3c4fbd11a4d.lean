-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_comap_killBlocksBelow_le_succ_f3c4fbd11a4d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:39:42.145493+00:00
-- url     : https://prove2.me/submissions/6ae046a3-c3fa-48ec-b6dd-118618fbf16f

import Mathlib
import Definitions.hex_76.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StSmallGenHeightsNonneg
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
import Theorems.hex_30.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_le_comap_killBlocksBelow_bce663656325
import Theorems.hex_31.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_killBlocksBelow_comp_9f0202346e94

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
theorem _root_.solution {V : Ideal (MRing ι)} (hVm : IsMultiHomogIdeal V) (j : ℕ) :
    V.comap (killBlocksBelow j) ≤ V.comap (killBlocksBelow (j + 1)) := by
  intro f hf
  have h := le_comap_killBlocksBelow (j + 1) hVm hf
  rw [Ideal.mem_comap, ← RingHom.comp_apply, killBlocksBelow_comp (Nat.le_succ j)] at h
  exact h
end GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
