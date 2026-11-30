-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.part_five_lower_at_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:14:42.56845+00:00
-- url     : https://prove2.me/submissions/1ba534fc-0b4c-433f-9c54-72a917253188

import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
import Definitions.hex_3e.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LogWeightMinusLogBBound
import Theorems.hex_f8.hex_3a.Thm_Formalism_MainNotions_StandardLattice_log_weight_minus_log_b_bound
import Theorems.hex_cc.hex_d0.Thm_Formalism_MainNotions_StandardLattice_place_dimension_lower_bound
import Theorems.hex_33.hex_66.Thm_Formalism_MainNotions_StandardLattice_log_X_lower_arithmetic
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_f9.hex_d4.Thm_Formalism_LogVandermondeBounds_StandardLattice_log_zetaR_le_one
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_04.Thm_Formalism_MainNotions_StandardLattice_explicit_gap_le_general_gap
import Theorems.hex_a2.hex_e8.Thm_Formalism_MainNotions_StandardLattice_identity_five_one_of_aux2b_of_aux2v
import Theorems.hex_42.hex_d2.Thm_Formalism_MainNotions_StandardLattice_local_index_formulas_and_bounds
import Theorems.hex_7e.hex_ab.Thm_Formalism_MainNotions_StandardLattice_massIdentity_holds
import Theorems.hex_f9.hex_37.Thm_Formalism_MainNotions_StandardLattice_one_sub_inv_pow_pos
import Theorems.hex_55.hex_9d.Thm_Formalism_MainNotions_StandardLattice_piN_pos
import Theorems.hex_43.hex_d8.Thm_Formalism_MainNotions_StandardLattice_piN_split
import Theorems.hex_80.hex_5f.Thm_Formalism_MainNotions_StandardLattice_rank_eq_sum
import Theorems.hex_2d.hex_1b.Thm_Formalism_MainNotions_StandardLattice_scale_one_le_L
import Theorems.hex_0b.hex_8d.Thm_Formalism_MainNotions_StandardLattice_three_le_level_of_section_B
import Theorems.hex_b3.hex_cc.Thm_Formalism_MainNotions_StandardLattice_weights_ge_one_section_B
import Theorems.hex_ed.hex_56.Thm_Formalism_MainNotions_StandardLattice_zetaR_eq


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
theorem _root_.solution (D : D7) (sc : Scale) (C0 CY : ℝ)
    (hx : 2 * (Real.log 8 + 1 + Real.log sc.x) ≤ sc.L)
    (h2b : MassRatio₂ D) (h2v : VolumeEqMass₂ D) (h3 : SigmaDegreeTwoSidedBoundOfGap D) (h4B : PartFourSectionBData D sc 8192 C0)
    (Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ) (hA : DataA D sc C0 CY Δ w) (u : D.what₂.Word) :
    lowS D sc w ≤ logXuD D u := by
  letI := D.host.cmStar
  obtain ⟨hB, hR⟩ := hA
  have hf0 : 0 < D.R.f := degree_pos_alt D
  have hfR : (1 : ℝ) ≤ D.R.f := by exact_mod_cast hf0
  have hfne : (D.R.f : ℝ) ≠ 0 := by linarith
  have hm2 := D.R.two_le_m
  have hk5 := D.R.m_add_three_le_k
  have hr := rank_eq_sum D
  unfold RowsA at hR
  obtain ⟨hl2v, hgL, h44, hmk, hmx, h2k, -, -⟩ := hR
  have hL := scale_one_le_L sc
  have hx1 := sc.one_lt_alt
  have hkR : (0 : ℝ) < D.R.k := by exact_mod_cast (by omega : 0 < D.R.k)
  have hmkR : (D.R.m : ℝ) ≤ D.R.k := by exact_mod_cast hmk
  have h44R : (44 : ℝ) ≤ D.R.m := by exact_mod_cast h44
  have hpi : Real.pi ≤ D.host.v := by
    unfold DataB at hB
    exact hB.1
  have hlogv : Real.log D.host.v ≤ sc.L := by
    unfold DataB at hB
    exact hB.2.1
  have hvpos : 0 < D.host.v := lt_of_lt_of_le Real.pi_pos hpi
  have hgR : ∀ i : Fin 2, (3 : ℝ) ≤ (D.host.g i : ℝ) := fun i => by
    exact_mod_cast three_le_level_of_section_B D sc C0 Δ w hB i
  obtain ⟨lv, hlvd⟩ : ∃ lv : ℝ, lv = Real.log (D.host.v / Real.pi) := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G : ℝ, G = Real.log ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨SW, hSWd⟩ : ∃ SW : ℝ, SW = ∑ ρ, ∑ j ∈ range D.R.m, Real.log (w j ρ) := ⟨_, rfl⟩
  have hlv0 : 0 ≤ lv := by
    rw [hlvd]
    exact Real.log_nonneg ((one_le_div Real.pi_pos).mpr hpi)
  have hlv : lv ≤ sc.L := by
    rw [hlvd, Real.log_div hvpos.ne' Real.pi_pos.ne']
    have := Real.log_pos (by linarith [Real.pi_gt_three] : (1 : ℝ) < Real.pi)
    linarith
  have hG : 0 ≤ G := by
    rw [hGd]
    exact Real.log_nonneg (by nlinarith [hgR 0, hgR 1])

  have hSL : -((D.R.f : ℝ) * ((D.R.m : ℝ) - 1)) ≤
      ∑ M ∈ Finset.Ioc D.R.k D.R.r, Real.log (Formalism.HermitianLatticesTheory.lValEta D.host.E M) := by
    have hterm : ∀ M ∈ Finset.Ioc D.R.k D.R.r, -(D.R.f : ℝ) ≤ Real.log (Formalism.HermitianLatticesTheory.lValEta D.host.E M) := by
      intro M hM
      have hM2 : 2 ≤ M := by
        rw [Finset.mem_Ioc] at hM
        omega
      have h1 := massIdentity_holds D M hM2
      have h2 := Formalism.LogVandermondeBounds.StandardLattice.log_zetaR_le_one M hM2
      rw [zetaR_eq] at h1
      have h3 := neg_abs_le (Real.log (Formalism.HermitianLatticesTheory.lValEta D.host.E M))
      nlinarith
    have h := Finset.card_nsmul_le_sum _ _ _ hterm
    rw [Nat.card_Ioc, nsmul_eq_mul] at h
    have hc : ((D.R.r - D.R.k : ℕ) : ℝ) = (D.R.m : ℝ) - 1 := by
      have h' : D.R.r - D.R.k + 1 = D.R.m := by omega
      have h'' : ((D.R.r - D.R.k : ℕ) : ℝ) + 1 = D.R.m := by exact_mod_cast h'
      linarith
    rw [hc] at h
    nlinarith

  have hSGi : ∀ i : Fin 2, -1 ≤ ∑ j ∈ Finset.Ioc D.R.k D.R.r, Real.log (1 - ((D.host.g i : ℝ) ^ j)⁻¹) := by
    intro i
    have hg2 : 2 ≤ D.host.g i := by
      have := three_le_level_of_section_B D sc C0 Δ w hB i
      omega
    have hpos : ∀ j ∈ Finset.Ioc D.R.k D.R.r, 0 < 1 - ((D.host.g i : ℝ) ^ j)⁻¹ := fun j hj =>
      one_sub_inv_pow_pos _ hg2 j (by rw [Finset.mem_Ioc] at hj; omega)
    rw [← Real.log_prod (fun j hj => (hpos j hj).ne')]
    have hsplit := piN_split D.R.k (D.R.r - D.R.k) (D.host.g i)
    rw [show D.R.k + (D.R.r - D.R.k) = D.R.r by omega] at hsplit
    have hpk := piN_pos D.R.k (D.host.g i) hg2
    have hprod : ∏ j ∈ Finset.Ioc D.R.k D.R.r, (1 - ((D.host.g i : ℝ) ^ j)⁻¹) =
        piN D.R.r (D.host.g i) / piN D.R.k (D.host.g i) := by
      rw [hsplit, mul_div_cancel_left₀ _ hpk.ne']
    rw [hprod]
    have h42 := ((local_index_formulas_and_bounds D).1 i).2.2.1
    have hgk : (9 : ℝ) ≤ (D.host.g i : ℝ) ^ (D.R.k + 1) := by
      calc (9 : ℝ) = 3 ^ 2 := by norm_num
        _ ≤ (D.host.g i : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) (hgR i) 2
        _ ≤ (D.host.g i : ℝ) ^ (D.R.k + 1) := pow_le_pow_right₀ (by linarith [hgR i]) (by omega)
    have hinv : ((D.host.g i : ℝ) ^ (D.R.k + 1))⁻¹ ≤ 1 / 9 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hgk
    have hrat : (7 : ℝ) / 9 ≤ piN D.R.r (D.host.g i) / piN D.R.k (D.host.g i) := by linarith
    have hrpos : 0 < piN D.R.r (D.host.g i) / piN D.R.k (D.host.g i) := by linarith
    have hl := Real.one_sub_inv_le_log_of_pos hrpos
    have hinv2 : (piN D.R.r (D.host.g i) / piN D.R.k (D.host.g i))⁻¹ ≤ 9 / 7 := by
      rw [show (9 : ℝ) / 7 = ((7 : ℝ) / 9)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) hrat
    linarith
  have hSG : -2 ≤ ∑ i : Fin 2, ∑ j ∈ Finset.Ioc D.R.k D.R.r, Real.log (1 - ((D.host.g i : ℝ) ^ j)⁻¹) := by
    rw [Fin.sum_univ_two]
    linarith [hSGi 0, hSGi 1]

  have hgap : ∀ ρ, GapAtLeast (rowSgn D) (rowLam D ρ) (spectralGapLowerBound D (1 / 3)) := by
    intro ρ a b hab
    exact le_trans (explicit_gap_le_general_gap D 8192 (1 / 3) le_rfl) (((h4B Δ w hB).2.1 ρ) a b hab)
  have hexp : Real.exp (-(D.R.r : ℝ)) ≤ 1 / 3 := by
    have hr2 : (2 : ℝ) ≤ D.R.r := by exact_mod_cast (by omega : 2 ≤ D.R.r)
    have h1 : Real.exp (-(D.R.r : ℝ)) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp 2
      linarith
    have h4 : (Real.exp 2)⁻¹ ≤ 1 / 3 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) h2
    have h5 : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    linarith
  have h3ρ : ∀ ρ, (2 / 3 : ℝ) * dimV (rowLam D ρ) ≤ D.dsig ρ := by
    intro ρ
    have h := (h3 (1 / 3) hexp (by norm_num) ρ (hgap ρ)).1
    have e : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    rw [e] at h
    exact h
  have hl23 : -1 ≤ Real.log (2 / 3) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
    norm_num at this
    linarith
  have hρ : ∀ ρ, -1 - 5 * (D.R.k : ℝ) * sc.L - ((D.R.k : ℝ) + 2 * D.R.k * sc.L) ≤
      Real.log (D.dsig ρ * facProd D.R.r / vand (uColR D u ρ)) -
        (D.R.k : ℝ) * ∑ j ∈ range D.R.m, Real.log (w j ρ) := by
    intro ρ
    have hpl := place_dimension_lower_bound D sc C0 Δ w hB h2k hx u ρ (h3ρ ρ)
    have hj : ∀ j ∈ range D.R.m, (D.R.k : ℝ) * Real.log (w j ρ) - ((D.R.k : ℝ) - 1) * Real.log (bN D ρ j) ≤
        (D.R.k : ℝ) / sc.x + 2 * sc.L :=
      fun j hj => log_weight_minus_log_b_bound D sc C0 Δ w hB ρ j (Finset.mem_range.mp hj)
    have hsum := Finset.sum_le_sum hj
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum
    have hmx' : (D.R.m : ℝ) * ((D.R.k : ℝ) / sc.x) ≤ D.R.k := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hmx hkR.le]
    have hmk' : (D.R.m : ℝ) * (2 * sc.L) ≤ 2 * D.R.k * sc.L := by
      nlinarith [mul_le_mul_of_nonneg_right hmkR (by linarith : (0 : ℝ) ≤ sc.L)]
    nlinarith
  have hSPW : (D.R.f : ℝ) * (-1 - 5 * D.R.k * sc.L - (D.R.k + 2 * D.R.k * sc.L)) ≤
      (∑ ρ, Real.log (D.dsig ρ * facProd D.R.r / vand (uColR D u ρ))) - (D.R.k : ℝ) * SW := by
    have h := Finset.sum_le_sum (fun ρ (_ : ρ ∈ (Finset.univ : Finset D.what₂.Tau)) => hρ ρ)
    rw [Finset.sum_const, Finset.card_univ, D.what₂.card_Tau, nsmul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum] at h
    rw [hSWd]
    linarith

  have hid : (D.R.f : ℝ) * D.R.k * logXuD D u =
      (D.R.f : ℝ) * (((D.R.m : ℝ) - 1) * D.R.k + (D.R.m : ℝ) * ((D.R.m : ℝ) - 1) / 2) * lv -
        (D.R.f : ℝ) * (((D.R.m : ℝ) - 1) / 2) * Real.log (2 * D.host.v) +
        ∑ M ∈ Finset.Ioc D.R.k D.R.r, Real.log (Formalism.HermitianLatticesTheory.lValEta D.host.E M) +
        (D.R.f : ℝ) * ((D.R.m : ℝ) * (2 * D.R.k + D.R.m - 1) / 2) * G +
        (D.R.f : ℝ) * ∑ i : Fin 2, ∑ j ∈ Finset.Ioc D.R.k D.R.r, Real.log (1 - ((D.host.g i : ℝ) ^ j)⁻¹) +
        ∑ ρ, Real.log (D.dsig ρ * facProd D.R.r / vand (uColR D u ρ)) := by
    rw [hlvd, hGd]
    exact identity_five_one_of_aux2b_of_aux2v D h2b h2v u
  have hinner : ∀ j ∈ range D.R.m, ∑ ρ, Real.log (w j ρ * D.host.v / Real.pi) =
      (∑ ρ, Real.log (w j ρ)) + D.R.f * lv := by
    intro j hj
    calc ∑ ρ, Real.log (w j ρ * D.host.v / Real.pi) = ∑ ρ, (Real.log (w j ρ) + lv) :=
          Finset.sum_congr rfl fun ρ _ => by
            have hw1 := weights_ge_one_section_B D sc C0 Δ w hB ρ j (Finset.mem_range.mp hj)
            rw [mul_div_assoc, Real.log_mul (by linarith) (div_pos hvpos Real.pi_pos).ne', hlvd]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, D.what₂.card_Tau, nsmul_eq_mul]
  have hlow : ∑ j ∈ range D.R.m, (1 / (D.R.f : ℝ)) * ∑ ρ, Real.log (w j ρ * D.host.v / Real.pi) =
      (1 / (D.R.f : ℝ)) * SW + D.R.m * lv := by
    calc _ = ∑ j ∈ range D.R.m, ((1 / (D.R.f : ℝ)) * ∑ ρ, Real.log (w j ρ) + lv) :=
          Finset.sum_congr rfl fun j hj => by
            rw [hinner j hj, mul_add, ← mul_assoc, one_div_mul_cancel hfne, one_mul]
      _ = (1 / (D.R.f : ℝ)) * ∑ j ∈ range D.R.m, ∑ ρ, Real.log (w j ρ) + D.R.m * lv := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = _ := by rw [hSWd, Finset.sum_comm]
  have hlogg : ∑ i : Fin 2, Real.log (D.host.g i : ℝ) = G := by
    rw [Fin.sum_univ_two, hGd, Real.log_mul (by linarith [hgR 0]) (by linarith [hgR 1])]
  have hlo : (D.R.f : ℝ) * D.R.k * lowS D sc w =
      (D.R.k : ℝ) * SW + D.R.f * D.R.k * D.R.m * lv + D.R.f * D.R.k * D.R.m * G - 11 * D.R.f * D.R.k * sc.L := by
    unfold lowS
    rw [hlow, hlogg]
    field_simp
  exact log_X_lower_arithmetic (D.R.f : ℝ) (D.R.k : ℝ) (D.R.m : ℝ) sc.L lv (Real.log (2 * D.host.v)) G _ _ _ SW
    (logXuD D u) (lowS D sc w) hfR h44R hmkR hL hlv0 hlv hl2v hG hSL hSG hSPW hid hlo
end Formalism.MainNotions.StandardLattice
