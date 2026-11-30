-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.tor_x_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:59:43.670489+00:00
-- url     : https://prove2.me/submissions/c175ec7e-effa-402d-bc3e-a31f21cad56f

import Mathlib
import Definitions.hex_39.hex_ff.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorTwo
import Definitions.hex_be.hex_af.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorLift
import Definitions.hex_33.hex_f3.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorContr
import Definitions.hex_8d.hex_a9.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorClose
import Definitions.hex_6b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorMain
import Theorems.hex_60.hex_35.Thm_ReciprocityTheory_ChartRestriction_L1_tor_nsmul_fix
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_b1.hex_e8.Thm_ReciprocityTheory_ChartRestriction_L1_formalGroup_nsmul_estimate
import Theorems.hex_9c.hex_a1.Thm_ReciprocityTheory_ChartRestriction_L1_good_model
import Theorems.hex_c8.hex_c9.Thm_ReciprocityTheory_ChartRestriction_L1_integral_of_not_mem_formalGroup
import Theorems.hex_23.hex_23.Thm_ReciprocityTheory_ChartRestriction_L1_norm_x_sub_le_of_formalGroup
import Theorems.hex_fc.hex_c3.Thm_ReciprocityTheory_ChartRestriction_L1_not_mem_formalGroup_sub
import Theorems.hex_26.hex_3e.Thm_ReciprocityTheory_ChartRestriction_L1_torsion_not_mem_formalGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped Classical
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open Formalism.L2.Th1.CM Formalism.ELL WeierstrassCurve
open Formalism.L2.Th1.E (px py IntCurve)
open Formalism.L2.Th1.A (shortW)
variable {l : ℕ} [Fact l.Prime] {g2 g3 : ℂ_[l]}
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (h : GoodPair l g2 g3) (P Q : (shortW g2 g3).toAffine.Point) (N : ℕ)
    (hN : ¬ l ∣ N) (hNP : N • P = 0) (h2 : P + P ≠ 0) (hD : InFormalGroupPoints (P - Q)) (n : ℕ)
    (hn : n ≡ 1 [MOD N]) : ‖px _ P - px _ (n • Q)‖ ≤ ‖uOf (n • (P - Q))‖ := by
  obtain ⟨hW, hΔ⟩ := good_model h
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact h2 (by simp)
  have hfix : n • P = P := tor_nsmul_fix P N n hNP hn
  have hsub : P - n • Q = n • (P - Q) := by
    rw [nsmul_sub, hfix]
  have hB : n • Q = P - n • (P - Q) := by
    rw [← hsub]; abel
  have hE : InFormalGroupPoints (n • (P - Q)) := (formalGroup_nsmul_estimate _ hW hΔ _ hD n).1
  by_cases h0 : n • (P - Q) = 0
  · have : n • Q = P := by rw [hB, h0, sub_zero]
    rw [this, sub_self, norm_zero]
    exact norm_nonneg _
  have hPE : ¬ InFormalGroupPoints P := torsion_not_mem_formalGroup h P N hN hNP hP0
  have hBE : ¬ InFormalGroupPoints (n • Q) := by
    rw [hB]; exact not_mem_formalGroup_sub h P _ hPE hE
  have h2E : ¬ InFormalGroupPoints (P + P) :=
    torsion_not_mem_formalGroup h (P + P) N hN (by rw [nsmul_add, hNP, add_zero]) h2
  have hS : P + n • Q = (P + P) - n • (P - Q) := by
    rw [hB]; abel
  have hSE : ¬ InFormalGroupPoints (P + n • Q) := by
    rw [hS]; exact not_mem_formalGroup_sub h _ _ h2E hE
  obtain ⟨_, _, hPy⟩ := integral_of_not_mem_formalGroup h P hPE
  obtain ⟨hB0, _, hBy⟩ := integral_of_not_mem_formalGroup h _ hBE
  obtain ⟨hS0, hSx, _⟩ := integral_of_not_mem_formalGroup h _ hSE
  have := norm_x_sub_le_of_formalGroup (shortW g2 g3) rfl rfl rfl hW P (n • Q) hP0 hB0 hPy hBy hS0 hSx
    (by rw [hsub]; exact h0) (by rw [hsub]; exact hE)
  rwa [hsub] at this
end ReciprocityTheory.ChartRestriction.L1
