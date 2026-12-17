-- Prove2me | solution 1 for EqTransfers.lemma_6_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:07:08.05305+00:00
-- url     : https://prove2.me/submissions/d3bfa1bf-4c6a-4260-ba33-523a77ea31ae

import Theorems.hex_51.hex_58.Thm_EqTransfers_lemma_5_7
import Theorems.hex_e9.hex_1b.Thm_EqTransfers_lemma_B_2
open EqTransfers Finset
variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

private theorem mass_one (π : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π) :
    ∑ a, AGT.profileProb π a = 1 := by
  change (∑ s : ∀ j,S j, ∏ j, π j (s j)) = 1
  rw [← Fintype.prod_sum]
  simp_rw [fun j => (hπ j).2, prod_const_one]

private theorem bounds (u : Fin N → (∀ i, S i) → ℝ) (hu : IsUnitGame u)
    (π : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π) (i : Fin N) :
    0 ≤ AGT.expectedPayoff u π i ∧ AGT.expectedPayoff u π i ≤ 1 := by
  have hw (s : ∀ j,S j) : 0 ≤ AGT.profileProb π s := prod_nonneg fun j _ => (hπ j).1 _
  constructor
  · exact sum_nonneg fun s _ => mul_nonneg (hw s) (hu i s).1
  · rw [← mass_one π hπ]
    exact sum_le_sum fun s _ => mul_le_of_le_one_right (hw s) (hu i s).2

theorem solution (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
    (V : ∀ i j, S i → S j → ℝ) (hP : IsPolymatrix u nbr V)
    (π : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π) (μ : ∀ i, S i → ℝ)
    (hμ : AGT.IsMixedProfile μ)
    (hmax : ∀ μ' : ∀ i, S i → ℝ, AGT.IsMixedProfile μ' →
      socialWelfare u μ' - 2 * ((N : ℝ) * (maxActions S : ℝ)) * sqNorm (μ' - π) ≤
        socialWelfare u μ - 2 * ((N : ℝ) * (maxActions S : ℝ)) * sqNorm (μ - π)) :
    ∀ i (q : S i → ℝ), AGT.IsLottery q →
      ∑ a, gradSW u π i a * (q a - π i a) ≤
        18 * ((N : ℝ) * (maxActions S : ℝ)) * eNorm (μ - π) := by
  classical
  intro i q hq
  let β : ℝ := N * (maxActions S : ℝ)
  let d := fun a => q a - μ i a
  let e := fun a => μ i a - π i a
  let L := ∑ a, (gradSW u μ i a - 4*β*e a)*d a
  let Q := ∑ a, d a^2
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have hopt : L ≤ 0 := by
    by_contra! hL
    let t := min 1 (L/(3*β*Q+1))
    have ht : 0 < t := lt_min zero_lt_one (div_pos hL (by positivity))
    have ht1 : t ≤ 1 := min_le_left ..
    have htQ := (le_div_iff₀ (by positivity : 0 < 3*β*Q+1)).mp (show t ≤ L/(3*β*Q+1) from min_le_right ..)
    let z := Function.update μ i ((1-t) • μ i + t • q)
    have hz : AGT.IsMixedProfile z := by
      intro j; by_cases hj : j = i
      · subst j; simp only [z,Function.update_self]
        exact convex_stdSimplex ℝ _ (hμ _) hq (sub_nonneg.mpr ht1) ht.le (by ring)
      · simpa [z,Function.update_of_ne hj] using hμ j
    have hz0 (a : S i) : z i a - μ i a = t * d a := by simp [z,d]; ring
    have hf := (abs_le.mp (lemma_5_7 u nbr V hP μ z hμ hz).2).1
    have hinner : pInner (gradSW u μ) (z-μ) = t*(∑ a, gradSW u μ i a * d a) := by
      unfold pInner; rw [sum_eq_single i]
      · simp only [Pi.sub_apply,hz0,mul_sum]; apply sum_congr rfl; intro a _; ring
      · intro j _ hj; simp [z,Function.update_of_ne hj]
      · simp
    have hnorm : (∑ j, blockSqNorm (z j-μ j)) = t^2*Q := by
      rw [sum_eq_single i]
      · simp [blockSqNorm,Pi.sub_apply,hz0,mul_pow,Q,mul_sum]
      · intro j _ hj; simp [z,Function.update_of_ne hj,blockSqNorm]
      · simp
    have hpen : sqNorm (z-π) - sqNorm (μ-π) = 2*t*(∑ a, e a*d a) + t^2*Q := by
      unfold sqNorm; rw [← sum_sub_distrib,sum_eq_single i]
      · simp only [Q,mul_sum,← sum_add_distrib,← sum_sub_distrib]
        apply sum_congr rfl; intro a _; simp [z,e,d]; ring
      · intro j _ hj; simp [z,Function.update_of_ne hj]
      · simp
    rw [hinner,hnorm] at hf
    change -(β*_) ≤ _ at hf
    have hm := hmax z hz
    change _ - 2*β*_ ≤ _ - 2*β*_ at hm
    have hLform : L = (∑ a, gradSW u μ i a*d a) - 4*β*(∑ a, e a*d a) := by
      simp [L,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr htQ), congrArg (fun z : ℝ => 2*β*z) hpen,
      congrArg (fun z : ℝ => t*z) hLform]
  obtain ⟨c,hc⟩ := (lemma_5_7 u nbr V hP π μ hπ hμ).1
  let r := fun a => gradSW u μ i a - gradSW u π i a - c i
  let B := eNorm (μ-π)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have block (x : ∀ i,S i → ℝ) : Real.sqrt (∑ a, (x i a)^2) ≤ eNorm x :=
    Real.sqrt_le_sqrt (single_le_sum (f := fun j => ∑ a, (x j a)^2) (fun j _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
  have hr : Real.sqrt (∑ a, (-r a)^2) ≤ 2*β*B := by
    simp only [neg_sq]
    exact (block _).trans hc
  have he : Real.sqrt (∑ a, e a^2) ≤ B := block (μ-π)
  have hd : Real.sqrt Q ≤ 2 := by
    apply Real.sqrt_le_iff.mpr; refine ⟨by norm_num, ?_⟩
    have bound (p : S i → ℝ) (hp : AGT.IsLottery p) (a : S i) : p a ≤ 1 :=
      hp.2 ▸ single_le_sum (f := p) (fun b _ => hp.1 b) (mem_univ a)
    have h := sum_le_sum (s := univ) fun a _ => (show d a^2 ≤ q a+μ i a by
      dsimp [d]; nlinarith [mul_nonneg (hq.1 a) (sub_nonneg.mpr (bound q hq a)),
        mul_nonneg ((hμ i).1 a) (sub_nonneg.mpr (bound _ (hμ i) a)), mul_nonneg (hq.1 a) ((hμ i).1 a)])
    rw [sum_add_distrib,hq.2,(hμ i).2] at h; linarith
  have hgrade (a : S i) : 0 ≤ gradSW u π i a ∧ gradSW u π i a ≤ N := by
    have hx : AGT.IsMixedProfile (unilDev π i a) := by
      intro j; by_cases hj : j = i
      · subst j; simp only [unilDev,Function.update_self]
        exact ⟨fun b => by simp [pureLottery]; split <;> norm_num, by simp [pureLottery]⟩
      · simpa [unilDev,Function.update_of_ne hj] using hπ j
    rw [lemma_B_2 u π hπ]
    exact ⟨sum_nonneg fun j _ => (bounds u hP.2.2.2 _ hx j).1, by simpa using sum_le_sum (s := univ) (fun j _ => (bounds u hP.2.2.2 _ hx j).2)⟩
  have hg : Real.sqrt (∑ a, (gradSW u π i a)^2) ≤ β := by
    apply Real.sqrt_le_iff.mpr; refine ⟨hβ, ?_⟩
    have hc' : (Fintype.card (S i) : ℝ) ≤ maxActions S := by exact_mod_cast le_sup (f := fun j => Fintype.card (S j)) (mem_univ i)
    have hA : (1 : ℝ) ≤ maxActions S := le_trans (by exact_mod_cast Fintype.card_pos (α := S i)) hc'
    have hs := sum_le_sum (s := univ) (fun a _ => pow_le_pow_left₀ (hgrade a).1 (hgrade a).2 2)
    simp only [sum_const,card_univ,nsmul_eq_mul] at hs
    dsimp [β]; nlinarith [mul_nonneg (sq_nonneg (N : ℝ)) (sub_nonneg.mpr hc'),
      mul_nonneg (sq_nonneg (N : ℝ)) (show 0 ≤ (maxActions S : ℝ)^2 - maxActions S by nlinarith)]
  have h1 := (Real.sum_mul_le_sqrt_mul_sqrt univ (fun a => -r a) d).trans (mul_le_mul hr hd (Real.sqrt_nonneg _) (by positivity))
  have h2 := (Real.sum_mul_le_sqrt_mul_sqrt univ e d).trans (mul_le_mul he hd (Real.sqrt_nonneg _) hB)
  have h3 := (Real.sum_mul_le_sqrt_mul_sqrt univ (gradSW u π i) e).trans (mul_le_mul hg he (Real.sqrt_nonneg _) hβ)
  have hz : ∑ a, c i*d a = 0 := by simp [← mul_sum,d,sum_sub_distrib,hq.2,(hμ i).2]
  have hid : ∑ a, gradSW u π i a*(q a-π i a) = L + 4*β*(∑ a, e a*d a) + (∑ a, -r a*d a) +
      (∑ a, gradSW u π i a*e a) - ∑ a, c i*d a := by
    simp only [L,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl; intro a _; dsimp [d,e,r]; ring
  rw [hid,hz]; change _ ≤ 18*β*B
  nlinarith [mul_nonneg hβ (sub_nonneg.mpr h2),mul_nonneg hβ hB]
