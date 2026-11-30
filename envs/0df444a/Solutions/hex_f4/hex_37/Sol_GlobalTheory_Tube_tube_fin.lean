-- Prove2me | solution 1 for GlobalTheory.Tube.tube_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:45:06.210136+00:00
-- url     : https://prove2.me/submissions/1c34c011-61b7-4102-9fd8-7615dc025721

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KapMulLast
import Theorems.hex_3d.hex_10.Thm_GlobalTheory_Tube_entry_le
import Theorems.hex_8e.hex_db.Thm_GlobalTheory_Tube_closed_G
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e4.hex_7a.Thm_GlobalTheory_GramExp_isMatGroup_UH
import Theorems.hex_bf.hex_49.Thm_GlobalTheory_MatHaar_haar_unique_locFinite_openPos
import Theorems.hex_dd.hex_2d.Thm_GlobalTheory_Tube_Hd_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.Tube
variable {k : ℕ} {η : ℝ}
namespace GlobalTheory.Tube
theorem _root_.solution (hη : η = 1 ∨ η = -1) {μ : Measure (PI.MtM (k + 1))} (hμ : PI.IsHaarOnM (UH (Hd k η)) μ) {t : ℝ}
    (ht : t ≤ 1) : μ (tubeO k η t) < ⊤ := by
  have h := (GlobalTheory.MatHaar.haar_unique_locFinite_openPos _ _ μ (GlobalTheory.GramExp.isMatGroup_UH _ (Hd_sq k hη)) hμ).2.1
    (Metric.closedBall 0 2 ∩ {g : PI.MtM (k + 1) | Matrix.of g ∈ UH (Hd k η)})
    ((isCompact_closedBall _ _).inter_right (closed_G hη)) (fun x hx => hx.2)
  refine lt_of_le_of_lt (measure_mono fun g hg => Set.mem_inter ?_ hg.1) h
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  exact fun j => entry_le hη hg.1 (hg.2.le.trans ht) i j
end GlobalTheory.Tube
