-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.std_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:05:38.10663+00:00
-- url     : https://prove2.me/submissions/894b4a07-0eaf-49cf-b581-af90fbe2dc32

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Theorems.hex_e2.hex_5c.Thm_Formalism_MainNotions_BridgeLemma_std_L_ge
import Theorems.hex_bd.hex_a9.Thm_Formalism_MainNotions_BridgeLemma_m_le_k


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
variable {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT C0 : ℝ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (H : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (hCl : 8 ≤ Cl) :
    (8 : ℝ) ≤ D.R.m ∧ (D.R.m : ℝ) ≤ D.R.k ∧ 8 * (D.R.m : ℝ) ^ 2 ≤ D.R.k ∧ (D.R.k : ℝ) ^ 2 ≤ (D.s.Del : ℝ) ∧
      (1 : ℝ) ≤ D.R.f := by
  obtain ⟨_, _, h3, _, _, _, h7, _, _, _, _, _, _, _, _, _, _, _, _, h20, _, _, _, h24, _⟩ := H.1
  have hL := std_L_ge D large₂
  have hm8 : (8 : ℝ) ≤ D.R.m := le_trans hCl h24
  have hmk := m_le_k D
  have hf : (1 : ℝ) ≤ D.R.f := by
    have h2 := D.R.two_le_m
    have : 1 ≤ D.R.f := le_trans (Nat.one_le_pow _ _ (by omega)) h3
    exact_mod_cast this
  have hk8 : 8 * (D.R.m : ℝ) ^ 2 ≤ D.R.k := by
    refine le_trans ?_ h7
    have : (D.R.m : ℝ) ^ 2 ≤ (D.R.m : ℝ) ^ 2 * large₂.sc.L := le_mul_of_one_le_right (by positivity) hL
    nlinarith [sq_nonneg (D.R.m : ℝ)]
  have hk1 : (1 : ℝ) ≤ D.R.k := by linarith
  refine ⟨hm8, hmk, hk8, ?_, hf⟩
  refine le_trans ?_ h20
  have hbase : (D.R.k : ℝ) ≤ (D.R.k : ℝ) * D.R.f * large₂.sc.L := by
    have : (D.R.k : ℝ) ≤ (D.R.k : ℝ) * D.R.f := le_mul_of_one_le_right (by linarith) hf
    exact le_trans this (le_mul_of_one_le_right (by positivity) hL)
  have h1 : (1 : ℝ) ≤ (D.R.k : ℝ) * D.R.f * large₂.sc.L := le_trans hk1 hbase
  calc (D.R.k : ℝ) ^ 2 ≤ ((D.R.k : ℝ) * D.R.f * large₂.sc.L) ^ 2 := by gcongr
    _ = ((D.R.k : ℝ) * D.R.f * large₂.sc.L) ^ (2 : ℝ) := by norm_cast
    _ ≤ ((D.R.k : ℝ) * D.R.f * large₂.sc.L) ^ Cl := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
end Formalism.MainNotions.BridgeLemma
