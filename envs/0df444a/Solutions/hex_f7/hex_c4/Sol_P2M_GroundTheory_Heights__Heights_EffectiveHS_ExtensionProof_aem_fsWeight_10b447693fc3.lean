-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_fsWeight_10b447693fc3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:07:56.90541+00:00
-- url     : https://prove2.me/submissions/06b4347c-f532-4700-8b34-bf27b30e1f82

import Mathlib
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Theorems.hex_22.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_of_continuousOn_8e622981f183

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
variable {X : EmbDatum D}
namespace GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
theorem _root_.solution {N : ℕ} (A : FinHolAtlas D U) (k : Fin A.n) (e : Fin N → Fin A.n → U → ℂ)
    (he : ∀ i, ContinuousOn (e i k ∘ (A.chart k).symm) (A.chart k).target) :
    AEMeasurable (fun y => fsWeight e k ((A.chart k).symm y)) (volume.restrict (piece A k)) := by
  unfold fsWeight
  exact (Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
    (aem_of_continuousOn A k (he i)).norm.pow_const 2).log
end GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
