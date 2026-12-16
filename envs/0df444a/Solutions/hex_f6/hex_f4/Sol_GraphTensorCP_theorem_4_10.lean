-- Prove2me | solution 1 for GraphTensorCP.theorem_4_10
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-16T05:51:35.571321+00:00
-- url     : https://prove2.me/submissions/f78f621f-26b6-4ed3-9ddf-3fb156866cc8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_8a.hex_f8.Def_GraphTensorCP_wt
import Definitions.hex_30.hex_20.Def_mme_tensor_rank
import Definitions.hex_e5.hex_3d.Def_GraphTensorCP_specWeight
import Definitions.hex_46.hex_59.Def_GraphTensorCP_profile
import Definitions.hex_13.hex_e3.Def_mme_duality
import Theorems.hex_2d.hex_60.Thm_GraphTensorCP_lemma_2_25
import Theorems.hex_f2.hex_13.Thm_GraphTensorCP_lemma_2_28
import Theorems.hex_7b.hex_c4.Thm_GraphTensorCP_proposition_A_4
import Theorems.hex_87.hex_97.Thm_GraphTensorCP_lemma_4_2
import Theorems.hex_c8.hex_e1.Thm_GraphTensorCP_lemma_4_5
import Theorems.hex_eb.hex_63.Thm_GraphTensorCP_lemma_4_8
import Theorems.hex_c8.hex_90.Thm_GraphTensorCP_lemma_4_9

universe u
open GraphTensorCP

private lemma tPhi_pos {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (φ : Spec K n hn) :
    0 < tPhi φ := by
  have h225 := lemma_2_25 hn φ
  have hm : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  let i0 : Fin n := ⟨0, by omega⟩
  have hterm : ∑ j : Fin n, (if i0 < j then specWeight φ i0 j else 0) ≤
      ∑ i : Fin n, ∑ j : Fin n, if i < j then specWeight φ i j else 0 :=
    Finset.single_le_sum (f := fun i => ∑ j : Fin n, if i < j then specWeight φ i j else 0)
      (fun i _ => Finset.sum_nonneg fun j _ =>
        by split_ifs with hij <;> [exact (h225.1 i j hij).1; exact le_rfl])
      (Finset.mem_univ i0)
  dsimp [tPhi]
  exact mul_pos (one_div_pos.mpr hm) (lt_of_lt_of_le zero_lt_one (le_trans h225.2.2.2.2 hterm))

private lemma tPhi_le_of_three_le {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (hn3 : 3 ≤ n)
    (φ : Spec K n hn) : tPhi φ ≤ (n : ℝ) / (2 * ((n : ℝ) - 1)) := by
  obtain ⟨hpos_p, hsym_p, hnorm_p, hup_p⟩ := lemma_4_2 hn hn3 φ
  have ht_pos : 0 < tPhi φ := tPhi_pos hn φ
  have h1eq : Function.update (fun _ : Fin (n - 1) => 1) ⟨n - 2, by omega⟩ 1 = fun _ => 1 := by
    ext j; by_cases hj : j = ⟨n - 2, by omega⟩ <;> simp [hj]
  have hone_p : profile φ (fun _ => 1) = 1 := by simpa [h1eq] using hnorm_p 1 Nat.one_pos
  have hdiag := lemma_4_9 hn3 (profile φ) hpos_p hsym_p hone_p
    (lemma_4_5 hn hn3 φ) (lemma_4_8 hn hn3 φ)
  have hgrowth : ∀ a : ℕ, 2 ≤ a →
      2 * ((n : ℝ) - 1) / (n : ℝ) ≤
        (1 / tPhi φ) * (1 + Real.log ((n - 1 : ℕ) : ℝ) / Real.log (a : ℝ)) := by
    intro a ha2
    have ha_pos : 0 < a := by omega
    have hg := hdiag a ha_pos
    have hu := hup_p (fun _ => a) (fun _ => ha_pos)
    have hout_le : ((1 + ∑ _j : Fin (n - 1), (a - 1) : ℕ) : ℝ) ≤
        ((n - 1 : ℕ) : ℝ) * (a : ℝ) := by
      have hnat : 1 + ∑ _j : Fin (n - 1), (a - 1) ≤ (n - 1) * a := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have : (n - 1) * a = (n - 1) * (a - 1) + (n - 1) := by
          conv_lhs => rw [show a = (a - 1) + 1 by omega]
          rw [mul_add, mul_one]
        omega
      exact_mod_cast hnat
    have hsand : (a : ℝ) ^ (2 * ((n : ℝ) - 1) / (n : ℝ)) ≤
        (((n - 1 : ℕ) : ℝ) * (a : ℝ)) ^ (1 / tPhi φ) :=
      hg.trans (hu.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hout_le (by positivity)))
    have haR_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha2
    have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos haR_gt1
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hsand
    rw [Real.log_rpow (by linarith), Real.log_rpow (mul_pos hn1_pos (by linarith)),
      Real.log_mul hn1_pos.ne' (by linarith)] at hlog
    have hdiv := (div_le_div_iff_of_pos_right hloga_pos).mpr hlog
    have hrhs : (1 / tPhi φ * (Real.log ((n - 1 : ℕ) : ℝ) + Real.log (a : ℝ))) / Real.log (a : ℝ) =
        (1 / tPhi φ) * (1 + Real.log ((n - 1 : ℕ) : ℝ) / Real.log (a : ℝ)) := by
      field_simp [hloga_pos.ne']; ring
    rw [mul_div_cancel_right₀ _ hloga_pos.ne', hrhs] at hdiv
    exact hdiv
  have hlim_le : 2 * ((n : ℝ) - 1) / (n : ℝ) ≤ 1 / tPhi φ := by
    have htend : Filter.Tendsto
        (fun m : ℕ => (1 / tPhi φ) *
          (1 + Real.log ((n - 1 : ℕ) : ℝ) / Real.log (((2 ^ (m + 1) : ℕ) : ℝ))))
        Filter.atTop (nhds ((1 / tPhi φ) * (1 + 0))) := by
      refine Filter.Tendsto.const_mul _ (tendsto_const_nhds.add ?_)
      have hlog_pow : ∀ m : ℕ, Real.log (((2 ^ (m + 1) : ℕ) : ℝ)) =
          ((m + 1 : ℕ) : ℝ) * Real.log 2 := fun m => by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      simp_rw [hlog_pow, div_mul_eq_div_div]
      have h1 : Filter.Tendsto
          (fun m : ℕ => (Real.log ((n - 1 : ℕ) : ℝ) / Real.log 2) * (((m + 1 : ℕ) : ℝ))⁻¹)
          Filter.atTop (nhds ((Real.log ((n - 1 : ℕ) : ℝ) / Real.log 2) * 0)) :=
        tendsto_const_nhds.mul
          ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
      simp only [mul_zero] at h1
      exact h1.congr fun m => by ring
    simp only [add_zero, mul_one] at htend
    exact ge_of_tendsto htend <| Filter.Eventually.of_forall fun m =>
      hgrowth (2 ^ (m + 1)) (by
        have : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right zero_lt_two (by omega)
        simpa using this)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  rw [div_le_div_iff₀ hn_pos ht_pos] at hlim_le
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem solution {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    ((n ^ 2 / 4 : ℕ) : ℝ) ≤
        Real.logb 2 (MME.tensorAsymptoticRank (wt K (graphDim (⊤ : SimpleGraph (Fin n)) 2))) ∧
      Real.logb 2 (MME.tensorAsymptoticRank (wt K (graphDim (⊤ : SimpleGraph (Fin n)) 2))) ≤
        (n : ℝ) ^ 2 / 4 := by
  have hn1 : 1 < n := by omega
  have hlow : ((n ^ 2 / 4 : ℕ) : ℝ) ≤
      Real.logb 2 (MME.tensorAsymptoticRank (wt K (graphDim (⊤ : SimpleGraph (Fin n)) 2))) := by
    rw [← (lemma_2_28 hn1).2.1 ⊤]
    exact (proposition_A_4 hn1).2.2
  refine ⟨hlow, ?_⟩
  rw [← (lemma_2_28 hn1).2.1 ⊤]
  refine ciSup_le fun φ => ?_
  have hsum_eq : ∑ i : Fin n, ∑ j : Fin n,
      (if i < j then (⊤ : SimpleGraph (Fin n)).adjMatrix ℝ i j * specWeight φ i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, (if i < j then specWeight φ i j else 0) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · simp [SimpleGraph.adjMatrix_apply, hij.ne]
    · rfl
  rw [hsum_eq]
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have h01 := ((lemma_2_25 hn1 φ).1 0 1 (by decide)).2
    simp only [Fin.sum_univ_two, Fin.isValue]
    norm_num
    linarith
  · have ht := tPhi_le_of_three_le hn1 hn3 φ
    have hm_ne : (n.choose 2 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : 2 ≤ n)).ne'
    have hsum_tPhi : ∑ i : Fin n, ∑ j : Fin n, (if i < j then specWeight φ i j else 0) =
        (n.choose 2 : ℝ) * tPhi φ := by
      dsimp [tPhi]; field_simp [hm_ne]
    have hch2 : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hnat2 : n.choose 2 * 2 = n * (n - 1) :=
        Nat.choose_two_right n ▸ Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
      have hR : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat2
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hR
      linarith
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    calc ∑ i : Fin n, ∑ j : Fin n, (if i < j then specWeight φ i j else 0)
        = (n.choose 2 : ℝ) * tPhi φ := hsum_tPhi
      _ ≤ (n.choose 2 : ℝ) * ((n : ℝ) / (2 * ((n : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
      _ = (n : ℝ) ^ 2 / 4 := by
          rw [hch2]; field_simp [hn1_ne]; ring
