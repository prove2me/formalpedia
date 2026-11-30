-- Prove2me | solution 1 for MultiPurchaseMNL.claim_2
-- status  : ACCEPTED   (prove)
-- author  : @Anders Rodem
-- created : 2026-11-29T14:35:22.46148+00:00
-- url     : https://prove2.me/submissions/a199ab1b-4220-4e05-9ae0-f31537382967

import Mathlib
import Definitions.hex_6c.hex_44.Def_McFadden1974_RandomUtility_Model
import Definitions.hex_1b.hex_0d.Def_MultiPurchaseMNL_Model
import Definitions.hex_dc.hex_11.Def_MultiPurchaseMNL_ValueFunction
open MultiPurchaseMNL

/-- Bai, Feldman, Segev, Topaloglu, Wagner, *Assortment Optimization under the Multi-Purchase
Multinomial Logit Choice Model*, author manuscript (Apr 2023), **Claim 2**, p.20: let `S ∈ F` be an
assortment and let `Q ⊆ S` be a subset of products with `|S \ Q| ≤ m_max`. Then
`w(Q ∩ L) ≥ W/(1+δ)² − δ · w(Q ∩ H*)`.

The setting is that of §4.1–§4.2, pp.17–18: `0 < ϵ ≤ 1`, `δ = ϵ/(6m_max)`, a heavy set `H*`
(`H` below) with `|H*| ≥ N = 6m²_max/ϵ`, its light set `L`, a guess `W` and the family `F`.

**Formalization Note.** The paper has `|H*| = N` and `1/ϵ` an integer; here `|H*| ≥ 6m²_max/ϵ` and
`ϵ ∈ (0, 1]` (the proof uses only `m_max/|H*| ≤ δ`). -/
theorem solution {n mmax : ℕ} (I : Instance n mmax) (hI : I.Standing) (ε δ : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδ : δ = ε / (6 * mmax)) (H : Finset (Fin n))
    (hH : 6 * (mmax : ℝ) ^ 2 / ε ≤ H.card) (W : ℝ) (S : Finset (Fin n)) (hS : InF I H δ W S)
    (Q : Finset (Fin n)) (hQ : Q ⊆ S) (hSQ : (S \ Q).card ≤ mmax) :
    W / (1 + δ) ^ 2 - δ * wsum I (Q ∩ H) ≤ wsum I (Q ∩ light I H) := by
  classical
  have hm : 0 < (mmax : ℝ) := by exact_mod_cast (show 0 < mmax from hI.one_le_mmax)
  have hm1 : (1 : ℝ) ≤ mmax := by exact_mod_cast hI.one_le_mmax
  have hd : 0 < δ := by rw [hδ]; positivity
  have hprod : δ * (6 * mmax) = ε := by rw [hδ]; field_simp
  have hd1 : δ ≤ 1 := by rw [hδ]; apply (div_le_one (by positivity)).2; linarith
  have hratio : (mmax : ℝ) ≤ δ * H.card := by
    have h := (div_le_iff₀ hε).1 hH
    apply le_of_mul_le_mul_right (a := (6 * (mmax : ℝ))) _ (by positivity)
    nlinarith [show δ * (6 * (mmax : ℝ)) * H.card = ε * H.card by rw [hprod]]
  have hnon : H.Nonempty := by
    apply Finset.card_pos.mp; by_contra! he; have h0 : H.card = 0 := Nat.eq_zero_of_le_zero he
    rw [h0, Nat.cast_zero, mul_zero] at hratio; linarith
  obtain ⟨a, ha, hmin⟩ := H.exists_min_image I.w hnon
  let D := (S ∩ light I H) \ Q
  let E := H \ Q
  let T := Q ∩ H
  have hdE : Disjoint D E := by
    apply Finset.disjoint_left.mpr; intro i hi hj
    have hl := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hi).1).2
    exact (Finset.mem_filter.mp hl).2.1 (Finset.mem_sdiff.mp hj).1
  have hcombine : D ∪ E ⊆ S \ Q := by
    intro i hi; rcases Finset.mem_union.mp hi with h | h
    · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).1, (Finset.mem_sdiff.mp h).2⟩
    · exact Finset.mem_sdiff.mpr ⟨hS.2.1 (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
  have hcounts : D.card + E.card ≤ mmax := by
    rw [← Finset.card_union_of_disjoint hdE]; exact (Finset.card_le_card hcombine).trans hSQ
  have hsplit : E.card + T.card = H.card := by
    dsimp [E, T]; rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
  have hcounts' : (D.card : ℝ) + E.card ≤ mmax := by exact_mod_cast hcounts
  have hsplit' : (E.card : ℝ) + T.card = H.card := by exact_mod_cast hsplit
  have hcard : (D.card : ℝ) ≤ δ * T.card := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (Nat.cast_nonneg (α := ℝ) E.card), congrArg (δ * ·) hsplit']
  have hsumD : wsum I D ≤ D.card * I.w a := by
    calc
      _ ≤ ∑ _i ∈ D, I.w a := by
        apply Finset.sum_le_sum; intro i hi
        have hl := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hi).1).2
        exact (Finset.mem_filter.mp hl).2.2 a ha
      _ = _ := by simp
  have hsumT : (T.card : ℝ) * I.w a ≤ wsum I T := by
    calc
      _ = ∑ _i ∈ T, I.w a := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => hmin i (Finset.mem_inter.mp hi).2
  have hremain : wsum I D + wsum I (Q ∩ light I H) = wsum I (S ∩ light I H) := by
    have hin : Q ∩ light I H ⊆ S ∩ light I H := Finset.inter_subset_inter_right hQ
    have he : D = (S ∩ light I H) \ (Q ∩ light I H) := by ext i; simp [D]; tauto
    rw [he]; exact Finset.sum_sdiff hin
  have hbound : wsum I D ≤ δ * wsum I T := calc
    _ ≤ _ := hsumD
    _ ≤ (δ * T.card) * I.w a := mul_le_mul_of_nonneg_right hcard (hI.w_pos a).le
    _ = δ * ((T.card : ℝ) * I.w a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsumT hd.le
  dsimp [T] at hbound; linarith [hS.2.2.1]
