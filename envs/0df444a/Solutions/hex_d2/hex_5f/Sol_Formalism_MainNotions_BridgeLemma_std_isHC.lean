-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.std_isHC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:28:11.374777+00:00
-- url     : https://prove2.me/submissions/33cf22f6-ae57-4a29-b675-3f696eb8b40c

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Theorems.hex_72.hex_36.Thm_Formalism_MainNotions_BridgeLemma_std_two_rS
import Theorems.hex_46.hex_6e.Thm_Formalism_MainNotions_BridgeLemma_std_lamD_cloud
import Theorems.hex_3f.hex_fd.Thm_Formalism_MainNotions_BridgeLemma_std_lamD_node
import Theorems.hex_26.hex_f6.Thm_Formalism_MainNotions_BridgeLemma_std_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge Formalism.QuantumDeterminants
variable (D : D7) (large₂ : SizeData₂ D) {C' Cl Cg cb Cu cT CT C0 : ℝ}
variable {D large₂}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (H : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (τ : D.what₂.Tau) : IsHCParam (lamD D τ) := by
  refine ⟨std_anti H τ, fun a => ?_⟩
  obtain ⟨t, ht⟩ := D.R.k_even
  have hN : (((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) - 1) / 2 = ((D.R.rS + t : ℕ) : ℝ) := by
    rw [ht]; push_cast; ring
  rw [hN]
  by_cases h : a.val < D.R.k - 1
  · rw [std_lamD_cloud D τ a h]
    unfold vOne
    rw [dif_pos ⟨by omega, by omega⟩]
    obtain ⟨z, hz⟩ := (D.hc τ).v_int ⟨a.val + 1 - 1, by omega⟩
    refine ⟨z - (D.R.rS + t : ℕ), ?_⟩
    rw [hz]; push_cast; ring
  · rw [std_lamD_node D τ a h]
    have hm := std_two_rS D
    have hk := D.R.m_add_three_le_k
    have h3 : a.val - (D.R.k - 1) < D.R.m := by have := a.isLt; omega
    unfold bOne
    rw [dif_pos ⟨by omega, by omega⟩]
    obtain ⟨z, hz⟩ := (D.hc τ).b_int ⟨a.val - (D.R.k - 1) + 1 - 1, by omega⟩
    refine ⟨-z - (D.R.rS + t : ℕ), ?_⟩
    rw [hz]; push_cast; ring
end Formalism.MainNotions.BridgeLemma
