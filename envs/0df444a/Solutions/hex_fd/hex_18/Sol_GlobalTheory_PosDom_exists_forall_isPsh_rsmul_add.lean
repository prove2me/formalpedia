-- Prove2me | solution 1 for GlobalTheory.PosDom.exists_forall_isPsh_rsmul_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:46:17.379937+00:00
-- url     : https://prove2.me/submissions/90f81470-076b-41a5-a916-8eb69510098c

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BoundaryPolynomialFunctions
import Definitions.hex_d8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialsBoundedByPositive
import Theorems.hex_8c.hex_68.Thm_GlobalTheory_PosDom_contDiffAt_two_of_isPotential
import Theorems.hex_dd.hex_44.Thm_GlobalTheory_PosDom_isPotential_rsmul_real
import Theorems.hex_8e.hex_a1.Thm_GlobalTheory_PosDom_exists_pos_sub_isPsh
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PosDom
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.PosDom
theorem _root_.solution [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (P L : LocPot X)
    (hP : IsPotential A P) (hpos : IsPosPot A P) (hL : IsPotential A L) :
    ∃ K₀ : ℝ, ∀ K, K₀ ≤ K → IsPsh A (P.rsmul K + L) := by
  obtain ⟨k, hk, h⟩ := exists_pos_sub_isPsh A P (L.rsmul (-1)) hP hpos (isPotential_rsmul_real hL (-1))
  refine ⟨k⁻¹, fun K hK x j y hy w => ?_⟩
  have hPy := contDiffAt_two_of_isPotential hP x j hy.1 hy.2.1
  have hLy := contDiffAt_two_of_isPotential hL x j hy.1 hy.2.2
  have h1 := h x j y hy w
  have e1 : (P + (L.rsmul (-1)).rsmul (-k)).φ x ∘ (A.chart j).symm =
      fun v => (P.φ x ∘ (A.chart j).symm) v + k * (L.φ x ∘ (A.chart j).symm) v := by
    funext v
    change P.φ x _ + -k * (-1 * L.φ x _) = P.φ x _ + k * L.φ x _
    ring
  have e2 : (P.rsmul K + L).φ x ∘ (A.chart j).symm =
      fun v => (L.φ x ∘ (A.chart j).symm) v + K * (P.φ x ∘ (A.chart j).symm) v := by
    funext v
    exact add_comm _ _
  rw [e1, levi_add_smul k hPy hLy] at h1
  rw [e2, levi_add_smul K hLy hPy]
  have h0 : 0 ≤ levi (P.φ x ∘ (A.chart j).symm) y w := by
    rcases eq_or_ne w 0 with h0 | h0
    · rw [h0, levi_zero]
    · exact (hpos x j y ⟨hy.1, hy.2.1⟩ w h0).le
  have h2 := mul_nonneg (inv_pos.2 hk).le h1
  rw [mul_add, inv_mul_cancel_left₀ hk.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_right hK h0
  linarith
end GlobalTheory.PosDom
