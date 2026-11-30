-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.levelStatement_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:25:20.452962+00:00
-- url     : https://prove2.me/submissions/59e7df97-6d61-41c8-b925-989a4731ba73

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_bd.hex_f2.Thm_Formalism_MainNotions_StandardLattice_gap_bound_mono
import Theorems.hex_ed.hex_27.Thm_Formalism_MainNotions_StandardLattice_exponent_pos_of_rank_le_pow
import Theorems.hex_70.hex_60.Thm_Formalism_MainNotions_StandardLattice_gap_bound_at_one_third
import Theorems.hex_a2.hex_9d.Thm_Formalism_MainNotions_StandardLattice_parameter_gap_under_section_B
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge
import Theorems.hex_a1.hex_94.Thm_Formalism_BasicNotions_Ranks_r_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
    ∃ x0 : ℝ, ∀ (D : D7) (Lv : LevelData D) (sc : Scale), sc.eps = eps → x0 ≤ sc.x → PartFourSectionBStatement D Lv sc C3 C0 := by
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop heps).eventually_ge_atTop (9 * max C3 0 * C0))
  refine ⟨x0, fun D Lv sc he hx h4 Δ w hB => ?_⟩
  obtain ⟨-, -, -, -, h4d, -, -, -, -, h4h⟩ := h4
  have hk := D.R.k_ge
  have hB' := hB
  obtain ⟨-, -, -, -, h5, h6, -⟩ := hB'
  have hg : ∀ i : Fin 2, 2 * D.R.f * D.R.k < D.host.g i - 1 := by
    intro i
    have h1 := (h6 i).1
    have hb : (1 : ℝ) ≤ sc.b := by
      unfold Scale.b
      exact Real.one_le_exp (by unfold Scale.L; exact (Real.rpow_pos_of_pos (lt_trans one_pos sc.one_lt_alt) _).le)
    have hk0 : (0 : ℝ) ≤ D.R.k := by positivity
    have h2 : (D.R.k : ℝ) ^ 8 ≤ (D.host.g i : ℝ) :=
      le_trans (pow_le_pow_left₀ hk0 (by nlinarith) 8) h1
    have h3 : D.R.k ^ 8 ≤ D.host.g i := by exact_mod_cast h2
    have hf : D.R.f ≤ D.R.k := D.R.f_le_k
    have h4 : 2 * D.R.f * D.R.k + 1 < D.R.k ^ 8 := by
      have e1 : 2 * D.R.f * D.R.k ≤ 2 * (D.R.k * D.R.k) := by nlinarith
      have e2 : D.R.k ^ 8 = (D.R.k * D.R.k) * (D.R.k ^ 6) := by ring
      have e3 : 5 ^ 6 ≤ D.R.k ^ 6 := Nat.pow_le_pow_left hk 6
      have e4 : 25 ≤ D.R.k * D.R.k := by nlinarith
      rw [e2]
      nlinarith
    omega
  have hgap : ∀ ρ, GapAtLeast (rowSgn D) (rowLam D ρ) (gap3 D C3 (1 / 3)) := by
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
  exact ⟨hg, hgap, fun u => h4d ⟨0, hg 0⟩ u, h4h hgap⟩
end Formalism.MainNotions.StandardLattice
