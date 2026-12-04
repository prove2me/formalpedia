-- Prove2me | solution 1 for GlobalTheory.SignProj.sub_proj_mem_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:23:08.567628+00:00
-- url     : https://prove2.me/submissions/6197189e-9212-48e0-a535-b361b22921e8

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitInclMemExtSubIff
import Definitions.hex_f8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIdempotentSplitting
import Theorems.hex_4e.hex_e1.Thm_GlobalTheory_SignProj_hD_sub_left
import Theorems.hex_e8.hex_8b.Thm_GlobalTheory_SignProj_hD_proj_f
import Theorems.hex_e2.hex_fb.Thm_GlobalTheory_SignProj_hD_proj_e
import Theorems.hex_cc.hex_37.Thm_GlobalTheory_SignProj_neg_eq_one_iff
import Theorems.hex_67.hex_b0.Thm_GlobalTheory_SignProj_neg_eq_neg_one_iff
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SignProj
open Formalism.BasicNotions GlobalTheory.Cusp GlobalTheory.TruncKer GlobalTheory.Chamber
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp IsIsotropic)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {V : HSpace E}
variable (Φ : WittFrame V) (u : SV (wittIndex V))
namespace GlobalTheory.SignProj
theorem _root_.solution (y : V.V) : y - proj Φ u y ∈ perp V (Φ.sub (-u)) := by
  have : Φ.sub (-u) ≤ LinearMap.ker (V.hT.flip (y - proj Φ u y)) := by
    refine Submodule.span_le.2 ?_
    rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · have hi' : u i = -1 := (neg_eq_one_iff _).1 hi
      show V.hD (y - proj Φ u y) (Φ.e i) = 0
      rw [hD_sub_left, hD_proj_e Φ u hi', sub_self]
    · have hi' : u i = 1 := (neg_eq_neg_one_iff _).1 hi
      show V.hD (y - proj Φ u y) (Φ.f i) = 0
      rw [hD_sub_left, hD_proj_f Φ u hi', sub_self]
  exact GlobalTheory.Cusp.mem_perp.2 fun x hx => this hx
end GlobalTheory.SignProj
