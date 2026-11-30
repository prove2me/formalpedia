-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_measurableSet_piece_0b28c8e4eadc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:52:02.797277+00:00
-- url     : https://prove2.me/submissions/d42bde3b-6618-4aec-a9ac-8d9570506fce

import Mathlib
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
variable {D : ℕ} {U : Type} [TopologicalSpace U]
namespace GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
theorem _root_.solution (A : FinHolAtlas D U) (k : Fin A.n) : MeasurableSet (piece A k) := by
  have h : piece A k = (A.chart k).target ∩ ⋂ l : Fin A.n, ⋂ (_ : l < k),
      ((A.chart k).target ∩ (A.chart k).symm ⁻¹' (A.chart l).source)ᶜ := by
    ext y
    simp only [piece, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, mem_preimage]
    constructor
    · rintro ⟨hy, h⟩
      exact ⟨hy, fun l hl hl' => h l hl hl'.2⟩
    · rintro ⟨hy, h⟩
      exact ⟨hy, fun l hl hl' => h l hl ⟨hy, hl'⟩⟩
  rw [h]
  exact (A.chart k).open_target.measurableSet.inter (MeasurableSet.iInter fun l =>
    MeasurableSet.iInter fun _ => ((A.chart k).continuousOn_symm.isOpen_inter_preimage
      (A.chart k).open_target (A.chart l).open_source).measurableSet.compl)
end GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
