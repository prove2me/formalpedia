-- Prove2me | solution 1 for EqTransfers.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:00:00.006534+00:00
-- url     : https://prove2.me/submissions/17a9ae3d-17ea-465b-9b87-06cb915de0e8

import Theorems.hex_e9.hex_1b.Thm_EqTransfers_lemma_B_2
open EqTransfers Finset
variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

private theorem proj_first {α : Type*} [Fintype α] [Nonempty α] (v z y : α → ℝ) (hy : AGT.IsLottery y)
    (hmin : ∀ w, AGT.IsLottery w → ∑ a, (y a-v a)^2 ≤ ∑ a, (w a-v a)^2)
    (hz : AGT.IsLottery z) :
    ∑ a, (v a - y a) * (z a - y a) ≤ 0 := by
  classical
  let L := ∑ a, (v a - y a) * (z a - y a)
  let Q := ∑ a, (z a - y a)^2
  change L ≤ 0
  by_contra! hL
  have hQ : 0 ≤ Q := sum_nonneg fun a _ => sq_nonneg _
  let t := min 1 (L / (Q+1))
  have ht : 0 < t := lt_min zero_lt_one (div_pos hL (by positivity))
  have ht1 : t ≤ 1 := min_le_left .. 
  have htQ : t * (Q+1) ≤ L := (le_div_iff₀ (by positivity : 0 < Q+1)).mp (min_le_right ..)
  have hz' : (1-t) • y + t • z ∈ stdSimplex ℝ α :=
    convex_stdSimplex ℝ α hy hz (sub_nonneg.mpr ht1) ht.le (by ring)
  have hm := hmin _ hz'
  have he : ∑ a, (((1-t) • y + t • z) a - v a)^2 =
      (∑ a, (y a - v a)^2) - (2*t)*L + t^2*Q := by
    simp only [L, Q, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    apply sum_congr rfl; intro a _; ring
  rw [he] at hm
  change (∑ a, (y a - v a)^2) ≤ _ at hm
  nlinarith [mul_nonneg ht.le (sub_nonneg.mpr htQ), mul_pos ht hL]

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

private theorem meanDevs (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ) (k i : Fin N) :
    AGT.expectedPayoff u π k = ∑ c, π i c * AGT.expectedPayoff u (unilDev π i c) k := by
  classical
  let w := fun a : ∀ j, S j => (∏ j ∈ univ.erase i, π j (a j)) * u k a
  have factor (s : S i → ℝ) :
      AGT.expectedPayoff u (Function.update π i s) k = ∑ a, s (a i) * w a := by
    apply sum_congr rfl; intro a _
    unfold AGT.profileProb
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self, mul_assoc]
    congr 2
    apply prod_congr rfl; intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  have h0 := factor (π i)
  simp only [Function.update_eq_self] at h0
  rw [h0]
  simp_rw [unilDev, factor, mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro a _
  simp [pureLottery, mul_ite, ite_mul, eq_comm]

theorem solution (u : Fin N → (∀ i, S i) → ℝ) (hU : IsUnitGame u)
    (π : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π) (lam : ℝ) (hlam0 : 0 < lam)
    (hlam : lam ≤ 1 / ((N : ℝ) * (maxActions S : ℝ)))
    (π' : ∀ i, S i → ℝ) (hπ' : IsProfileProj π' (π + lam • gradSW u π)) :
    ∀ i (c : S i), (∑ j, AGT.expectedPayoff u (unilDev π i c) j) - socialWelfare u π ≤
      3 / lam * Real.sqrt (∑ j, blockSqNorm (π' j - π j)) := by
  classical
  intro i c
  let g := gradSW u π i
  let x := π i
  let y := π' i
  let z := pureLottery c
  let v := fun a => x a + lam*g a
  let d := fun a => y a-x a
  have hz : AGT.IsLottery z := ⟨fun a => by simp [z, pureLottery]; split <;> norm_num, by simp [z, pureLottery]⟩
  have hmin (w : S i → ℝ) (hw : AGT.IsLottery w) :
      ∑ a, (y a - v a)^2 ≤ ∑ a, (w a - v a)^2 := by
    have hup : AGT.IsMixedProfile (Function.update π' i w) := by
      intro j; by_cases hj : j = i
      · subst j; simpa using hw
      · simpa [Function.update_of_ne hj] using hπ'.1 j
    have hb := hπ'.2 _ hup
    unfold sqNorm at hb
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => ∑ a,
      ((Function.update π' i w - (π + lam • gradSW u π)) j a)^2) (mem_univ i)] at hb
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self] at hb
    have he : (∑ j ∈ univ.erase i, ∑ a, (Function.update π' i w j a - (π j a + lam * gradSW u π j a))^2) =
        ∑ j ∈ univ.erase i, ∑ a, (π' j a - (π j a + lam * gradSW u π j a))^2 := by
      apply sum_congr rfl; intro j hj
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [he] at hb
    exact le_of_add_le_add_right hb
  have hv := proj_first v z y (hπ'.1 i) hmin hz
  have hmean : socialWelfare u π = ∑ a, π i a * g a := by
    unfold socialWelfare
    simp_rw [g, lemma_B_2 u π hπ, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => meanDevs u π j i
  have hgrad (a : S i) : 0 ≤ g a ∧ g a ≤ N := by
    have hu : AGT.IsMixedProfile (unilDev π i a) := by
      intro j; by_cases hj : j = i
      · subst j; simp only [unilDev, Function.update_self]
        exact ⟨fun b => by simp [pureLottery]; split <;> norm_num, by simp [pureLottery]⟩
      · simpa [unilDev, Function.update_of_ne hj] using hπ j
    dsimp only [g]; rw [lemma_B_2 u π hπ]
    exact ⟨sum_nonneg fun j _ => (bounds u hU _ hu j).1, by
      simpa using sum_le_sum (s := univ) (fun j _ => (bounds u hU _ hu j).2)⟩
  let B := Real.sqrt (∑ j, blockSqNorm (π' j - π j))
  have hd : Real.sqrt (∑ a, d a^2) ≤ B := by
    apply Real.sqrt_le_sqrt
    exact single_le_sum (f := fun j => blockSqNorm (π' j - π j))
      (fun j _ => sum_nonneg fun a _ => sq_nonneg _) (mem_univ i)
  have hdiam : Real.sqrt (∑ a, (z a - y a)^2) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr; refine ⟨by norm_num, ?_⟩
    have hy := hπ'.1 i
    have hlot (p : S i → ℝ) (hp : AGT.IsLottery p) (a : S i) : p a ≤ 1 :=
      hp.2 ▸ single_le_sum (f := p) (fun b _ => hp.1 b) (mem_univ a)
    have hsum := sum_le_sum (s := univ) fun a _ => (show (z a - y a)^2 ≤ z a + y a by
      nlinarith [mul_nonneg (hz.1 a) (sub_nonneg.mpr (hlot z hz a)),
        mul_nonneg (hy.1 a) (sub_nonneg.mpr (hlot y hy a)), mul_nonneg (hz.1 a) (hy.1 a)])
    rw [sum_add_distrib, hz.2, show ∑ a, y a = 1 from hy.2] at hsum
    linarith
  have hcard : (Fintype.card (S i) : ℝ) ≤ maxActions S := by
    exact_mod_cast (le_sup (f := fun j => Fintype.card (S j)) (mem_univ i))
  have hA : (1 : ℝ) ≤ maxActions S := le_trans (by exact_mod_cast Fintype.card_pos (α := S i)) hcard
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hscale := (le_div_iff₀ (mul_pos hN (by linarith : 0 < (maxActions S : ℝ)))).mp hlam
  have hg : Real.sqrt (∑ a, g a^2) ≤ N * (maxActions S : ℝ) := by
    apply Real.sqrt_le_iff.mpr; refine ⟨by positivity, ?_⟩
    have hs := sum_le_sum (s := univ) (fun a _ => pow_le_pow_left₀ (hgrad a).1 (hgrad a).2 2)
    simp only [sum_const, card_univ, nsmul_eq_mul] at hs
    nlinarith [mul_nonneg (sq_nonneg (N : ℝ)) (sub_nonneg.mpr hcard),
      mul_nonneg (sq_nonneg (N : ℝ)) (show 0 ≤ (maxActions S : ℝ)^2 - maxActions S by nlinarith)]
  let G := ∑ a, g a * (z a - x a)
  have hG : lam * G ≤ (∑ a, (z a - y a) * d a) + lam * (∑ a, g a * d a) := by
    rw [← sub_nonpos]; refine le_trans (le_of_eq ?_) hv
    simp only [G, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl; intro a _; dsimp [d,v]; ring
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun a => z a-y a) d
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt univ g d
  have h1' : (∑ a, (z a - y a)*d a) ≤ 2*B := h1.trans (mul_le_mul hdiam hd (Real.sqrt_nonneg _) (by norm_num))
  have h2' := h2.trans (mul_le_mul hg hd (Real.sqrt_nonneg _) (by positivity))
  have hval : (∑ j, AGT.expectedPayoff u (unilDev π i c) j) - socialWelfare u π = G := by
    rw [← lemma_B_2 u π hπ, hmean]
    simp [G,z,pureLottery,x,mul_sub,sum_sub_distrib,mul_ite, mul_comm]
    rfl
  rw [hval]
  change G ≤ 3 / lam * B
  have hfinal : lam * G ≤ 3*B := by
    nlinarith [mul_nonneg hlam0.le (sub_nonneg.mpr h2'),
      mul_nonneg (Real.sqrt_nonneg (∑ j, blockSqNorm (π' j - π j))) (sub_nonneg.mpr hscale)]
  field_simp
  linarith
