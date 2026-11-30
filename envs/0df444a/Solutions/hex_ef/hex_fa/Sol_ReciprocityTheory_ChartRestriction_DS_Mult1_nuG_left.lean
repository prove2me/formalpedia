-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.nuG_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:00:58.674636+00:00
-- url     : https://prove2.me/submissions/cc40eee5-bbf9-4d10-9f33-e7f1537228a4

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_26.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurGA
import Theorems.hex_00.hex_20.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_psiM_mem
import Theorems.hex_f9.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_measurableEmbedding_psiG
import Theorems.hex_91.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_map_nuG
import Theorems.hex_71.hex_73.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_psiG_mul__ff0f11fa579d
import Theorems.hex_f7.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_measurable_lmulM
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
section
end
section
variable {k r : ℕ}
end
section
variable {k r : ℕ}
private theorem nuG_map_eq_of_psiG_comm {μ : Measure (Mt k r)} (hμ : IsHaarOn (GV k r) μ)
    (f : Formalism.REAL.UJ (epsG k r) → Formalism.REAL.UJ (epsG k r)) (hf : Measurable f)
    (F : Mt k r → Mt k r) (hF : Measurable F) (hcomm : ∀ x, psiG k r (f x) = F (psiG k r x))
    (hFμ : μ.map F = μ) : (nuG μ).map f = nuG μ := by
  have he := measurableEmbedding_psiG k r
  have key : ((nuG μ).map f).map (psiG k r) = μ := by
    rw [Measure.map_map he.measurable hf]
    have hc : psiG k r ∘ f = F ∘ psiG k r := funext hcomm
    rw [hc, ← Measure.map_map hF he.measurable, map_nuG hμ, hFμ]
  calc (nuG μ).map f = (((nuG μ).map f).map (psiG k r)).comap (psiG k r) := (he.comap_map _).symm
    _ = nuG μ := by
      rw [key]
      try rfl
end
section
variable {k r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end
end ReciprocityTheory.ChartRestriction.DS.Mult1
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution {μ : Measure (Mt k r)} (hμ : IsHaarOn (GV k r) μ) : (nuG μ).IsMulLeftInvariant := by
  constructor
  intro u
  exact nuG_map_eq_of_psiG_comm hμ _ (continuous_mul_left u).measurable (lmulM (psiM k r u)) (measurable_lmulM _)
    (fun x => psiG_mul' u x) (hμ.left _ (psiM_mem u))
end ReciprocityTheory.ChartRestriction.DS.Mult1
