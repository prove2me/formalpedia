-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.gapB_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:32:28.278249+00:00
-- url     : https://prove2.me/submissions/3f144b2e-96b7-47be-b906-f8f7bfb5b2bb

import Definitions.hex_cd.hex_4d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalLinkOfPartStatementsWithDelta
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_0a.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_IntegralityOfCommutation
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Definitions.hex_5e.hex_a9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveExplicitHolds
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Definitions.hex_31.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_PlacesMin
import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge
import Theorems.hex_a1.hex_94.Thm_Formalism_BasicNotions_Ranks_r_eq
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ed.hex_27.Thm_Formalism_MainNotions_StandardLattice_exponent_pos_of_rank_le_pow
import Theorems.hex_70.hex_60.Thm_Formalism_MainNotions_StandardLattice_gap_bound_at_one_third
import Theorems.hex_bd.hex_f2.Thm_Formalism_MainNotions_StandardLattice_gap_bound_mono
import Theorems.hex_a2.hex_9d.Thm_Formalism_MainNotions_StandardLattice_parameter_gap_under_section_B
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (eps C3 C0 : ℝ) (heps : 0 < eps) :
    ∃ x0 : ℝ, ∀ (D : D7) (sc : Scale), sc.eps = eps → x0 ≤ sc.x →
      ∀ (Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ), DataB D sc C0 Δ w →
        ∀ ρ, GapAtLeast (rowSgn D) (rowLam D ρ) (gap3 D C3 (1 / 3)) := by
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop heps).eventually_ge_atTop (9 * max C3 0 * C0))
  refine ⟨x0, fun D sc he hx Δ w hB => ?_⟩
  have hB' := hB
  obtain ⟨-, -, -, -, h5, -, -⟩ := hB'
  intro ρ a b hab
  refine le_trans ?_ (parameter_gap_under_section_B D sc C0 Δ w hB ρ a b hab)
  refine le_trans (gap_bound_mono D C3 (max C3 0) _ (le_max_left _ _)) ?_
  refine le_trans (gap_bound_at_one_third D (max C3 0) (le_max_right _ _)) ?_
  have hC0 := exponent_pos_of_rank_le_pow D sc C0 h5
  have hL : 9 * max C3 0 * C0 ≤ sc.L := by unfold Scale.L; rw [he]; exact hx0 sc.x hx
  have hr : (1 : ℝ) ≤ D.R.r := by
    have := D.R.k_ge; have := D.R.r_eq; have := D.R.two_le_m
    exact_mod_cast (by omega : 1 ≤ D.R.r)
  have hf : (1 : ℝ) ≤ D.R.f := by
    have h2 : 2 ≤ D.R.f := le_trans D.R.two_le_m D.R.m_le_f
    exact_mod_cast le_trans one_le_two h2
  have hL0 : 0 ≤ sc.L := le_trans (by have := le_max_right C3 0; positivity) hL
  rw [le_div_iff₀ hC0]
  have e1 : (D.R.r : ℝ) ^ 9 ≤ (D.R.r : ℝ) ^ 19 := pow_le_pow_right₀ hr (by norm_num)
  have e2 : (1 : ℝ) ≤ (D.R.f : ℝ) ^ 5 := one_le_pow₀ hf
  calc 9 * max C3 0 * (D.R.r : ℝ) ^ 9 * C0 = (D.R.r : ℝ) ^ 9 * (9 * max C3 0 * C0) := by ring
    _ ≤ (D.R.r : ℝ) ^ 9 * sc.L := mul_le_mul_of_nonneg_left hL (by positivity)
    _ = (D.R.r : ℝ) ^ 9 * 1 * sc.L := by ring
    _ ≤ (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * sc.L :=
        mul_le_mul_of_nonneg_right (mul_le_mul e1 e2 zero_le_one (by positivity)) hL0
end Formalism.MainNotions.StandardLattice
