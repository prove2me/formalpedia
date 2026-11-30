-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.sig_mem_vfl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:05:57.133873+00:00
-- url     : https://prove2.me/submissions/8ec0a9cb-83f3-4896-acc0-4c9f6c8140d6

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_e4.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HpkMulVecMulVec
import Theorems.hex_9e.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gv_mul_inv
import Theorems.hex_ae.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gv_mul
import Theorems.hex_6a.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gv_inv_mem
import Theorems.hex_29.hex_58.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_mul_le
import Theorems.hex_c3.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_pos
import Theorems.hex_e5.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_rpow_neg_le
import Theorems.hex_3c.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_sig_mul
import Theorems.hex_b3.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_C_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution (X : SigData k r) (ha : 0 ≤ X.a) {g : Mat k r} (hg : g ∈ GV k r) {u : X.Hs}
    (hu : u ∈ Vfl X) : X.σ g u ∈ Vfl X := by
  obtain ⟨C, hC⟩ := hu
  have hgi : g⁻¹ ∈ GV k r := gv_inv_mem hg
  have hc : 0 < gN g⁻¹ := gN_pos hgi
  have hC0 : 0 ≤ C := C_nonneg (f := mc X u X.w) hC
  refine ⟨C * gN g⁻¹ ^ X.a, fun x hx => ?_⟩
  have hxg : x * g ∈ GV k r := gv_mul hx hg
  have e : mc X (X.σ g u) X.w x = mc X u X.w (x * g) := by
    unfold mc
    rw [sig_mul X hx hg, ContinuousLinearMap.comp_apply]
  rw [e]
  have hy : 0 < gN x := gN_pos hx
  have hle : gN x ≤ gN g⁻¹ * gN (x * g) := by
    have h1 := gN_mul_le (x * g) g⁻¹
    rw [Matrix.mul_assoc, gv_mul_inv hg, Matrix.mul_one] at h1
    rw [mul_comm (gN g⁻¹)]
    exact h1
  have key := rpow_neg_le hy hc ha hle
  calc ‖mc X u X.w (x * g)‖ ≤ C * gN (x * g) ^ (-X.a) := hC _ hxg
    _ ≤ C * (gN g⁻¹ ^ X.a * gN x ^ (-X.a)) := mul_le_mul_of_nonneg_left key hC0
    _ = C * gN g⁻¹ ^ X.a * gN x ^ (-X.a) := by ring
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
