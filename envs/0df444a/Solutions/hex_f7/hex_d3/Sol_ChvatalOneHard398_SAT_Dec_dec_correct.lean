-- Prove2me | solution 1 for ChvatalOneHard398.SAT.Dec.dec_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:11:48.711049+00:00
-- url     : https://prove2.me/submissions/3b2165cd-07ba-461d-999a-5f48af515a06

import Mathlib
import Definitions.hex_66.hex_ed.Def_ChvatalOneHard398_SAT_DecAlg
namespace ChvatalOneHard398.SAT.Dec
open ChvatalOneHard398.SAT
open scoped BigOperators
theorem lattice_basis {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.det ≠ 0) :
    ∃ b : Module.Basis (Fin m) ℝ (E m), lattice B = Submodule.span ℤ (Set.range b) := by
  have hli : LinearIndependent ℝ (fun j : Fin m => (WithLp.toLp 2 (fun i : Fin m => B i j) : E m)) := by
    have h0 : LinearIndependent ℝ (fun j : Fin m => (fun i : Fin m => B i j)) := by
      have := Matrix.linearIndependent_rows_of_det_ne_zero (A := B.transpose)
        (by rwa [Matrix.det_transpose])
      exact this
    exact h0.map' (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap
      (LinearEquiv.ker _)
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp), ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  rfl
theorem qdet_ne {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (hB : B.det ≠ 0) :
    ((Rat.castHom ℝ).mapMatrix B).det ≠ 0 := by
  rw [← RingHom.map_det]; simpa using hB
theorem exists_closest {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (hB : B.det ≠ 0) (t : E n) :
    ∃ v ∈ qLattice B, ‖v - t‖ = latticeDist (qLattice B) t := by
  obtain ⟨b, hb⟩ := lattice_basis _ (qdet_ne B hB)
  have hL : qLattice B = Submodule.span ℤ (Set.range b) := hb
  have hfin := ZSpan.setFinite_inter b (s := Metric.closedBall t ‖t‖) Metric.isBounded_closedBall
  set S := Metric.closedBall t ‖t‖ ∩ ↑(Submodule.span ℤ (Set.range ⇑b)) with hS
  have h0 : (0 : E n) ∈ S := by
    refine ⟨?_, Submodule.zero_mem _⟩
    simp [Metric.mem_closedBall, dist_eq_norm]
  obtain ⟨v, hvS, hvmin⟩ := hfin.toFinset.exists_min_image (fun w => ‖w - t‖)
    ⟨0, by simpa using h0⟩
  have hvS' : v ∈ S := by simpa using hvS
  have hvL : v ∈ qLattice B := by rw [hL]; exact hvS'.2
  refine ⟨v, hvL, ?_⟩
  have hleast : IsLeast {r : ℝ | ∃ w ∈ qLattice B, ‖w - t‖ = r} ‖v - t‖ := by
    refine ⟨⟨v, hvL, rfl⟩, ?_⟩
    rintro r ⟨w, hw, rfl⟩
    by_cases hwb : w ∈ Metric.closedBall t ‖t‖
    · exact hvmin w (by simp only [Set.Finite.mem_toFinset]; exact ⟨hwb, by rw [← hL]; exact hw⟩)
    · have hv0 := hvmin 0 (by simpa using h0)
      simp only [zero_sub, norm_neg] at hv0
      simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at hwb
      linarith
  unfold latticeDist
  exact hleast.csInf_eq.symm
theorem qVec_add_mul {n : ℕ} (B' : Matrix (Fin n) (Fin n) ℚ) (v0 : Fin n → ℚ) (y : Fin n → ℤ) :
    qVec (fun r => v0 r + ∑ j, B' r j * (y j : ℚ)) =
      qVec v0 + WithLp.toLp 2 (fun i => ∑ j, (B' i j : ℝ) * (y j : ℝ)) := by
  ext i
  simp [qVec]
theorem toLp_mul_mem {n : ℕ} (B' : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℤ) :
    (WithLp.toLp 2 (fun i => ∑ j, (B' i j : ℝ) * (y j : ℝ)) : E n) ∈ qLattice B' := by
  have : (WithLp.toLp 2 (fun i => ∑ j, (B' i j : ℝ) * (y j : ℝ)) : E n) =
      ∑ j, (y j) • (WithLp.toLp 2 (fun i : Fin n => (B' i j : ℝ)) : E n) := by
    ext i
    simp [mul_comm]
  rw [this]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
theorem outVec_mem {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (B' : Matrix (Fin n) (Fin n) ℚ)
    (v0 : Fin n → ℚ) (hL : qLattice B' = qLattice B) (hv0 : qVec v0 ∈ qLattice B) (y : Fin n → ℤ) :
    qVec (fun r => v0 r + ∑ j, B' r j * (y j : ℚ)) ∈ qLattice B := by
  rw [qVec_add_mul]
  exact Submodule.add_mem _ hv0 (hL ▸ toLp_mul_mem B' y)
theorem zVec_mulVec_mem {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
    zVec (M.mulVec x) ∈ zLattice M := by
  have : zVec (M.mulVec x) = ∑ j, (x j) • (WithLp.toLp 2 (fun i : Fin n => (M i j : ℝ)) : E n) := by
    ext i
    simp [zVec, Matrix.mulVec, dotProduct, mul_comm]
  rw [this]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
theorem lambda1_le_norm {n : ℕ} (L : Submodule ℤ (E n)) (v : E n) (hv : v ∈ L) (h0 : v ≠ 0) :
    RegevLWE.SmoothingLB.lambda1 L ≤ ‖v‖ := by
  apply csInf_le
  · exact ⟨0, by rintro r ⟨w, _, _, rfl⟩; exact norm_nonneg _⟩
  · exact ⟨v, hv, h0, rfl⟩
theorem lambda1_anti {n : ℕ} (L L' : Submodule ℤ (E n)) (hle : L ≤ L')
    (hne : ∃ v ∈ L, v ≠ 0) :
    RegevLWE.SmoothingLB.lambda1 L' ≤ RegevLWE.SmoothingLB.lambda1 L := by
  obtain ⟨v, hv, h0⟩ := hne
  apply csInf_le_csInf
  · exact ⟨0, by rintro r ⟨w, _, _, rfl⟩; exact norm_nonneg _⟩
  · exact ⟨‖v‖, v, hv, h0, rfl⟩
  · rintro r ⟨w, hw, hw0, rfl⟩
    exact ⟨w, hle hw, hw0, rfl⟩
theorem kernel_iff {n : ℕ} (M G H : Matrix (Fin n) (Fin n) ℤ) (d : ℤ) (hd : d ≠ 0)
    (hGM : G * M = d • 1) (hMG : M * G = d • 1)
    (hH : ∀ r j, H r j % (d.natAbs : ℤ) = G r j % (d.natAbs : ℤ)) (y : Fin n → ℤ) :
    y ∈ congruenceKernel d.natAbs H ↔ ∃ x, y = M.mulVec x := by
  have hcong : ∀ r, ((d.natAbs : ℤ) ∣ ∑ j, H r j * y j) ↔ ((d.natAbs : ℤ) ∣ (G.mulVec y) r) := by
    intro r
    have hdiff : (d.natAbs : ℤ) ∣ (∑ j, H r j * y j) - (G.mulVec y) r := by
      have : (∑ j, H r j * y j) - (G.mulVec y) r = ∑ j, (H r j - G r j) * y j := by
        simp [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
      rw [this]
      apply Finset.dvd_sum
      intro j _
      apply Dvd.dvd.mul_right
      exact Int.ModEq.dvd (hH r j).symm
    constructor
    · intro h
      have := dvd_sub h hdiff
      simpa using this
    · intro h
      have := dvd_add h hdiff
      simpa using this
  change (∀ r, (d.natAbs : ℤ) ∣ ∑ j, H r j * y j) ↔ _
  simp only [hcong]
  constructor
  · intro h
    choose w hw using h
    have h1 : M.mulVec (G.mulVec y) = d • y := by
      rw [Matrix.mulVec_mulVec, hMG]; ext r; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    have h2 : G.mulVec y = (d.natAbs : ℤ) • w := by ext r; simp [hw r]
    rw [h2, Matrix.mulVec_smul] at h1
    rcases Int.natAbs_eq d with hd' | hd'
    · refine ⟨w, ?_⟩
      ext r
      have hr := congrFun h1 r
      simp only [Pi.smul_apply, smul_eq_mul] at hr
      have hD : (d.natAbs : ℤ) ≠ 0 := by simpa using hd
      rw [← hd'] at hr
      exact (mul_left_cancel₀ hd hr).symm
    · refine ⟨-w, ?_⟩
      ext r
      have hr := congrFun h1 r
      simp only [Pi.smul_apply, smul_eq_mul] at hr
      rw [Matrix.mulVec_neg]
      simp only [Pi.neg_apply]
      have hD : (d.natAbs : ℤ) ≠ 0 := by simpa using hd
      have e : d * y r = (-(d.natAbs : ℤ)) * y r := congrArg (· * y r) hd'
      have : (d.natAbs : ℤ) * (-(M.mulVec w r)) = (d.natAbs : ℤ) * y r := by
        linear_combination -hr - e
      exact (mul_left_cancel₀ hD this).symm
  · rintro ⟨x, rfl⟩ r
    rw [Matrix.mulVec_mulVec, hGM]
    have : ((d • (1 : Matrix (Fin n) (Fin n) ℤ)).mulVec x) r = d * x r := by
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [this]
    exact Dvd.dvd.mul_right (Int.natAbs_dvd.mpr (dvd_refl d)) _
end ChvatalOneHard398.SAT.Dec
namespace ChvatalOneHard398.SAT.Dec
open scoped BigOperators
theorem mem_moduli {n q : ℕ} (hq : q ∈ moduli n) :
    ∃ p, Nat.Prime p ∧ p ≤ PP n ∧ q = p ^ Nat.log p (PP n) := by
  unfold moduli at hq
  simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
  obtain ⟨p, ⟨hp1, hp2⟩, rfl⟩ := hq
  exact ⟨p, hp2, by omega, rfl⟩
theorem moduli_ge_two {n q : ℕ} (hq : q ∈ moduli n) : 2 ≤ q := by
  obtain ⟨p, hp, hle, rfl⟩ := mem_moduli hq
  have hl : 0 < Nat.log p (PP n) := Nat.log_pos hp.one_lt hle
  calc 2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ Nat.log p (PP n) := Nat.pow_le_pow_right hp.pos hl
theorem moduli_le {n q : ℕ} (hq : q ∈ moduli n) : q ≤ PP n := by
  obtain ⟨p, hp, hle, rfl⟩ := mem_moduli hq
  have : PP n ≠ 0 := by have := hp.two_le; omega
  exact Nat.pow_log_le_self p this
theorem moduli_pairwise (n : ℕ) : (moduli n).Pairwise Nat.Coprime := by
  unfold moduli
  rw [List.pairwise_map]
  have hlt : ((List.range (PP n + 1)).filter (fun q => decide (Nat.Prime q))).Pairwise (· < ·) :=
    (List.pairwise_lt_range).filter _
  refine hlt.imp_of_mem ?_
  intro a b ha hb hab
  simp only [List.mem_filter, decide_eq_true_eq] at ha hb
  apply Nat.Coprime.pow
  exact (Nat.coprime_primes ha.2 hb.2).2 (ne_of_lt hab)
theorem moduli_prod_pos (n : ℕ) : 0 < (moduli n).prod := by
  apply List.prod_pos
  intro q hq; have := moduli_ge_two hq; omega
theorem pow_hmax_le (n : ℕ) {h : ℕ} (hh : h ≤ hmax n) : 2 ^ h ≤ (moduli n).prod := by
  calc 2 ^ h ≤ 2 ^ hmax n := Nat.pow_le_pow_right (by norm_num) hh
    _ ≤ _ := Nat.pow_log_le_self 2 (moduli_prod_pos n).ne'
theorem le_foldl_max' (l : List ℕ) (b : ℕ) : b ≤ l.foldl max b ∧ ∀ q ∈ l, q ≤ l.foldl max b := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (max b x)
    exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, h2⟩
theorem foldl_max_le (l : List ℕ) (b c : ℕ) (hb : b ≤ c) (hl : ∀ q ∈ l, q ≤ c) :
    l.foldl max b ≤ c := by
  induction l generalizing b with
  | nil => simpa using hb
  | cons x l ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le hb (hl x (by simp))) (fun q hq => hl q (by simp [hq]))
theorem pmax_le (n : ℕ) : (moduli n).foldl max 0 ≤ PP n :=
  foldl_max_le _ _ _ (Nat.zero_le _) (fun q hq => moduli_le hq)
theorem moduli_prod_eq (n : ℕ) :
    (moduli n).prod = ∏ p ∈ (Finset.range (PP n + 1)).filter Nat.Prime, p ^ Nat.log p (PP n) := by
  rw [Finset.prod_eq_multiset_prod]
  unfold moduli
  simp [Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe, Multiset.map_coe]
theorem choose_le_prod (n : ℕ) :
    (PP n).choose (PP n / 2) ≤ (moduli n).prod := by
  set P := PP n
  set C := P.choose (P / 2)
  have hC : C ≠ 0 := (Nat.choose_pos (Nat.div_le_self _ _)).ne'
  rw [moduli_prod_eq]
  conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hC]
  rw [Finsupp.prod]
  calc ∏ p ∈ C.factorization.support, p ^ C.factorization p
      ≤ ∏ p ∈ C.factorization.support, p ^ Nat.log p P := by
        apply Finset.prod_le_prod' 
        intro p hp
        have hp' : Nat.Prime p := Nat.prime_of_mem_primeFactors (by simpa using hp)
        exact Nat.pow_le_pow_right hp'.pos Nat.factorization_choose_le_log
    _ ≤ ∏ p ∈ (Finset.range (P + 1)).filter Nat.Prime, p ^ Nat.log p P := by
        apply Finset.prod_le_prod_of_subset_of_one_le'
        · intro p hp
          have hp' : Nat.Prime p := Nat.prime_of_mem_primeFactors (by simpa using hp)
          simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, hp'⟩
          by_contra hlt
          have : C.factorization p = 0 := Nat.factorization_choose_eq_zero_of_lt (by omega)
          exact (Finsupp.mem_support_iff.mp hp) this
        · intro p hp _
          simp only [Finset.mem_filter] at hp
          exact Nat.one_le_pow _ _ hp.2.pos
theorem four_pow_le_prod (n : ℕ) :
    4 ^ (n - n / 16) ≤ (2 * (n - n / 16) + 1) * (moduli n).prod := by
  have h := Nat.four_pow_le_two_mul_add_one_mul_central_binom (n - n / 16)
  have h2 := choose_le_prod n
  have hP : PP n = 2 * (n - n / 16) := rfl
  rw [hP, show 2 * (n - n / 16) / 2 = n - n / 16 by omega] at h2
  calc _ ≤ _ := h
    _ ≤ _ := Nat.mul_le_mul_left _ h2
theorem prod_le_pow (n : ℕ) : (moduli n).prod ≤ 2 ^ (PP n * (PP n + 1)) := by
  have hlen : (moduli n).length ≤ PP n + 1 := by
    unfold moduli; simp only [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  calc (moduli n).prod ≤ (PP n) ^ (moduli n).length :=
        List.prod_le_pow_card _ _ (fun q hq => moduli_le hq)
    _ ≤ (2 ^ PP n) ^ (moduli n).length := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ ≤ (2 ^ PP n) ^ (PP n + 1) := Nat.pow_le_pow_right (Nat.one_le_two_pow) hlen
    _ = 2 ^ (PP n * (PP n + 1)) := by rw [← pow_mul]
theorem hmax_le (n : ℕ) : hmax n ≤ PP n * (PP n + 1) := by
  have h1 := Nat.pow_log_le_self 2 (moduli_prod_pos n).ne'
  have h2 := prod_le_pow n
  have := le_trans h1 h2
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
theorem PP_le (n : ℕ) : PP n ≤ 2 * n := by unfold PP; omega
end ChvatalOneHard398.SAT.Dec
namespace ChvatalOneHard398.SAT.Dec
open Filter
noncomputable def nuR (n : ℕ) : ℝ := ((n:ℝ)+1)^4
theorem nu_cast (n : ℕ) : ((nu n : ℚ) : ℝ) = nuR n := by
  simp [nu, nuR]
def Good (n : ℕ) : Prop :=
  128 ≤ n ∧
  4*(nuR n+1)*(3/2:ℝ)^n*(2:ℝ)^(((n:ℝ)+1)/2) + 2*(3/2:ℝ)^n + 4 ≤
    (4:ℝ)^(n - n/16) / (2*((n - n/16 : ℕ):ℝ)+1) ∧
  (PP n:ℝ)*((1+1/nuR n)/(2*n) + 2*(n:ℝ)^(3/2:ℝ)/nuR n) ≤ 1 - Real.sqrt n/nuR n ∧
  (n:ℝ)^(3/2:ℝ)*(PP n)/2 < (1 - Real.sqrt n/nuR n)*(nuR n*(3/2:ℝ)^n) ∧
  1 < (1 - Real.sqrt n/nuR n)*(nuR n*(3/2:ℝ)^n) ∧
  0 < 1 - Real.sqrt n/nuR n
theorem sqrt_lt_nu (n : ℕ) : Real.sqrt n < nuR n := by
  have h1 : Real.sqrt n < (n:ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith
  have h2 : (n:ℝ) + 1 ≤ nuR n := by
    unfold nuR
    have : (1:ℝ) ≤ (n:ℝ)+1 := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    calc (n:ℝ)+1 = ((n:ℝ)+1)^1 := (pow_one _).symm
      _ ≤ ((n:ℝ)+1)^4 := pow_le_pow_right₀ this (by norm_num)
  linarith
theorem nu_pos (n : ℕ) : 0 < nuR n := by unfold nuR; positivity
theorem good5 (n : ℕ) : 0 < 1 - Real.sqrt n/nuR n := by
  have := sqrt_lt_nu n
  have hp := nu_pos n
  rw [sub_pos, div_lt_one hp]; exact this
theorem key_poly (n : ℕ) (hn : 1 ≤ n) :
    (1 - Real.sqrt n/nuR n)*(nuR n*(3/2:ℝ)^n) ≥ ((n:ℝ)+1)^4 - ((n:ℝ)+1) := by
  have hp := nu_pos n
  have e : (1 - Real.sqrt n/nuR n)*(nuR n*(3/2:ℝ)^n) = (nuR n - Real.sqrt n)*(3/2:ℝ)^n := by
    field_simp
  rw [e]
  have h1 : Real.sqrt n < (n:ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith
  have hpow : (1:ℝ) ≤ (3/2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hnn : 0 ≤ nuR n - Real.sqrt n := by linarith [sqrt_lt_nu n]
  calc (nuR n - Real.sqrt n)*(3/2:ℝ)^n ≥ (nuR n - Real.sqrt n) * 1 :=
        mul_le_mul_of_nonneg_left hpow hnn
    _ ≥ ((n:ℝ)+1)^4 - ((n:ℝ)+1) := by unfold nuR; linarith
theorem good4 (n : ℕ) (hn : 1 ≤ n) : 1 < (1 - Real.sqrt n/nuR n)*(nuR n*(3/2:ℝ)^n) := by
  have := key_poly n hn
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hy : (2:ℝ) ≤ (n:ℝ) + 1 := by linarith
  have h8 : (8:ℝ) ≤ ((n:ℝ)+1)^3 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hy 3
    norm_num at this; linarith
  have h4 : ((n:ℝ)+1)^4 = ((n:ℝ)+1) * ((n:ℝ)+1)^3 := by ring
  have : ((n:ℝ)+1) * 8 ≤ ((n:ℝ)+1) * ((n:ℝ)+1)^3 := mul_le_mul_of_nonneg_left h8 (by linarith)
  linarith
theorem rpow32_le (n : ℕ) (hn : 1 ≤ n) : (n:ℝ)^(3/2:ℝ) ≤ (n:ℝ)^2 := by
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have := Real.rpow_le_rpow_of_exponent_le hx (show (3/2:ℝ) ≤ 2 by norm_num)
  simpa using this
theorem PP_le_real (n : ℕ) : (PP n : ℝ) ≤ 15*(n:ℝ)/8 + 2 := by
  have h : 16 * (n / 16) + 15 ≥ n := by omega
  have h2 : PP n + 2 * (n/16) = 2 * n := by unfold PP; omega
  have h3 : ((PP n : ℕ) : ℝ) + 2 * ((n/16 : ℕ) : ℝ) = 2 * (n:ℝ) := by exact_mod_cast h2
  have h4 : 16 * ((n/16 : ℕ) : ℝ) + 15 ≥ (n:ℝ) := by exact_mod_cast h
  linarith
theorem good3 (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)^(3/2:ℝ)*(PP n)/2 < (1 - Real.sqrt n/nuR n)*(nuR n*(3/2:ℝ)^n) := by
  have h1 := key_poly n hn
  have h2 := rpow32_le n hn
  have hP : (PP n : ℝ) ≤ 2 * n := by exact_mod_cast PP_le n
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ (n:ℝ)^(3/2:ℝ) := by positivity
  have : (n:ℝ)^(3/2:ℝ)*(PP n)/2 ≤ (n:ℝ)^3 := by
    have := mul_le_mul h2 hP (by positivity) (by positivity)
    nlinarith
  nlinarith
theorem good2 (n : ℕ) (hn : 128 ≤ n) :
    (PP n:ℝ)*((1+1/nuR n)/(2*n) + 2*(n:ℝ)^(3/2:ℝ)/nuR n) ≤ 1 - Real.sqrt n/nuR n := by
  have hx : (128:ℝ) ≤ n := by exact_mod_cast hn
  set x : ℝ := (n:ℝ) with hxdef
  have hx0 : 0 < x := by linarith
  have hnu : x^4 ≤ nuR n := by
    unfold nuR; exact pow_le_pow_left₀ hx0.le (by linarith) 4
  have hx4 : 0 < x^4 := by positivity
  have hpos := nu_pos n
  have hP := PP_le_real n
  have hP0 : (0:ℝ) ≤ PP n := by positivity
  have t1 : (1+1/nuR n)/(2*x) ≤ (1+1/x)/(2*x) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 1/nuR n ≤ 1/x := by
      apply one_div_le_one_div_of_le hx0
      have h3 : 1 ≤ x^3 := one_le_pow₀ (by linarith)
      have : x ≤ x^4 := by
        have := mul_le_mul_of_nonneg_left h3 hx0.le
        nlinarith
      linarith
    linarith
  have t2 : 2*x^(3/2:ℝ)/nuR n ≤ 2/x^2 := by
    have hr := rpow32_le n (by omega)
    rw [div_le_div_iff₀ hpos (by positivity)]
    have : x^2 * x^2 = x^4 := by ring
    nlinarith [sq_nonneg x]
  have t3 : Real.sqrt x/nuR n ≤ 1/x := by
    have hs : Real.sqrt x ≤ x := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    rw [div_le_div_iff₀ hpos hx0]
    have h2 : x^2 ≤ x^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : Real.sqrt x * x ≤ x * x := mul_le_mul_of_nonneg_right hs hx0.le
    nlinarith
  have hsum : (PP n:ℝ)*((1+1/nuR n)/(2*x) + 2*x^(3/2:ℝ)/nuR n) ≤
      (15*x/8+2)*((1+1/x)/(2*x) + 2/x^2) := by
    apply mul_le_mul hP (by linarith) (by positivity) (by positivity)
  have e : (15*x/8+2)*((1+1/x)/(2*x) + 2/x^2) + 1/x = 15/16 + 107/(16*x) + 5/x^2 := by
    field_simp; ring
  have b1 : 107/(16*x) ≤ 107/2048 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have b2 : 5/x^2 ≤ 5/16384 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  linarith
theorem four_pow_ge (n : ℕ) : (3.6:ℝ)^n ≤ (4:ℝ)^(n - n/16) := by
  have hk : 15 * n ≤ 16 * (n - n/16) := by omega
  have h16 : ((3.6:ℝ)^n)^16 ≤ ((4:ℝ)^(n - n/16))^16 := by
    rw [← pow_mul, ← pow_mul]
    calc (3.6:ℝ)^(n*16) = ((3.6:ℝ)^16)^n := by rw [← pow_mul, mul_comm]
      _ ≤ ((4:ℝ)^15)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      _ = (4:ℝ)^(15*n) := by rw [← pow_mul]
      _ ≤ (4:ℝ)^(16*(n - n/16)) := pow_le_pow_right₀ (by norm_num) hk
      _ = (4:ℝ)^((n - n/16)*16) := by rw [mul_comm]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h16
theorem rpow_half (n : ℕ) : (2:ℝ)^(((n:ℝ)+1)/2) = Real.sqrt 2 ^ (n+1) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1; push_cast; ring
theorem eventually_g1 : ∀ᶠ n : ℕ in atTop,
    4*(nuR n+1)*(3/2:ℝ)^n*(2:ℝ)^(((n:ℝ)+1)/2) + 2*(3/2:ℝ)^n + 4 ≤
      (4:ℝ)^(n - n/16) / (2*((n - n/16 : ℕ):ℝ)+1) := by
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = 213/360 := ⟨_, rfl⟩
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 5
    (r := r) (by rw [hrdef, abs_of_pos (by norm_num)]; norm_num)
  have hev := (tendsto_order.1 ht).2 (1/1152) (by norm_num)
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hs2 : Real.sqrt 2 ≤ 3/2 := by
    rw [Real.sqrt_le_left] <;> norm_num
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hc : 3/2 * Real.sqrt 2 ≤ (2.13:ℝ) := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have ha : (3/2:ℝ)^n*(2:ℝ)^(((n:ℝ)+1)/2) ≤ (3/2) * (2.13:ℝ)^n := by
    rw [rpow_half, pow_succ, ← mul_assoc, ← mul_pow, mul_comm _ (Real.sqrt 2)]
    calc Real.sqrt 2 * (3/2 * Real.sqrt 2)^n ≤ 3/2 * (2.13:ℝ)^n :=
          mul_le_mul hs2 (pow_le_pow_left₀ (by positivity) hc n) (by positivity) (by norm_num)
      _ = _ := by ring
  have hb : (3/2:ℝ)^n ≤ (2.13:ℝ)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h1 : (1:ℝ) ≤ (2.13:ℝ)^n := one_le_pow₀ (by norm_num)
  have hnu1 : nuR n + 2 ≤ 3*((n:ℝ)+1)^4 := by
    unfold nuR; nlinarith [pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) (show (1:ℝ) ≤ (n:ℝ)+1 by linarith) 4]
  have hk1 : (2*((n - n/16 : ℕ):ℝ)+1) ≤ 2*((n:ℝ)+1) := by
    have : ((n - n/16 : ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (n/16)
    linarith
  have hk0 : (0:ℝ) < 2*((n - n/16 : ℕ):ℝ)+1 := by positivity
  have hpos := nu_pos n
  have hL : 4*(nuR n+1)*(3/2:ℝ)^n*(2:ℝ)^(((n:ℝ)+1)/2) + 2*(3/2:ℝ)^n + 4 ≤
      6*(nuR n + 2)*(2.13:ℝ)^n := by
    have := mul_le_mul_of_nonneg_left ha (show 0 ≤ 4*(nuR n+1) by positivity)
    nlinarith
  have h5 : ((n:ℝ)+1)^5 ≤ 32*(n:ℝ)^5 := by
    have : (n:ℝ)+1 ≤ 2*n := by linarith
    calc ((n:ℝ)+1)^5 ≤ (2*(n:ℝ))^5 := pow_le_pow_left₀ (by positivity) this 5
      _ = 32*(n:ℝ)^5 := by ring
  have hr : (2.13:ℝ)^n = r^n * (3.6:ℝ)^n := by
    rw [← mul_pow, hrdef]; norm_num
  have h36 := four_pow_ge n
  rw [le_div_iff₀ hk0]
  have hA : 6*(nuR n + 2)*(2.13:ℝ)^n * (2*((n - n/16 : ℕ):ℝ)+1) ≤
      36*((n:ℝ)+1)^5 * (2.13:ℝ)^n := by
    have e1 := mul_le_mul hnu1 hk1 (by positivity) (by positivity)
    have : 6*(nuR n + 2)*(2*((n - n/16 : ℕ):ℝ)+1) ≤ 36*((n:ℝ)+1)^5 := by nlinarith
    nlinarith
  have hB : 36*((n:ℝ)+1)^5 * (2.13:ℝ)^n ≤ (3.6:ℝ)^n := by
    rw [hr]
    have hn5 : (n:ℝ)^5 * r^n < 1/1152 := hn
    have hr0 : 0 ≤ r^n := by positivity
    have h36p : 0 < (3.6:ℝ)^n := by positivity
    have h5r := mul_le_mul_of_nonneg_right h5 hr0
    have e1 : 36*((n:ℝ)+1)^5 * r^n = 36 * (((n:ℝ)+1)^5 * r^n) := by ring
    have e2 : 32*(n:ℝ)^5 * r^n = 32 * ((n:ℝ)^5 * r^n) := by ring
    have : 36*((n:ℝ)+1)^5 * r^n ≤ 1 := by rw [e1]; rw [e2] at h5r; linarith
    nlinarith
  nlinarith
theorem eventually_good : ∀ᶠ n in atTop, Good n := by
  filter_upwards [eventually_g1, eventually_ge_atTop 128] with n h1 h2
  exact ⟨h2, h1, good2 n h2, good3 n (by omega), good4 n (by omega), good5 n⟩
end ChvatalOneHard398.SAT.Dec
namespace ChvatalOneHard398.SAT.Dec
open ChvatalOneHard398.SAT
open scoped BigOperators
def Sdiag {n : ℕ} (i : Fin n) (k : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.diagonal (fun r => if r = i then (2:ℤ)^k else 1)
def cdiag {n : ℕ} (i : Fin n) (k : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.diagonal (fun r => if r = i then 1 else (2:ℤ)^k)
def InBox (h : ℕ) {n : ℕ} (v : Fin n → ℤ) : Prop :=
  ∀ r, -((2:ℤ)^(h-1) - 1) ≤ v r ∧ v r ≤ (2:ℤ)^(h-1)
theorem InBox.mono {h h' n : ℕ} {v : Fin n → ℤ} (hh : h ≤ h') (hv : InBox h v) : InBox h' v := by
  intro r
  have : (2:ℤ)^(h-1) ≤ 2^(h'-1) := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨a, b⟩ := hv r
  constructor <;> linarith
theorem mulVec_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.det ≠ 0) (e : Fin n → ℤ)
    (h : M.mulVec e = 0) : e = 0 := by
  have h1 : M.adjugate.mulVec (M.mulVec e) = M.det • e := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    ext r; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [h, Matrix.mulVec_zero] at h1
  ext r
  have := congrFun h1 r
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
  rcases mul_eq_zero.1 this.symm with h0 | h0
  · exact absurd h0 hM
  · simpa using h0
theorem mulVec_inj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.det ≠ 0) (x y : Fin n → ℤ)
    (h : M.mulVec x = M.mulVec y) : x = y := by
  have := mulVec_eq_zero M hM (x - y) (by rw [Matrix.mulVec_sub, h, sub_self])
  exact sub_eq_zero.1 this
theorem base_kernel {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (h : ℕ)
    (hdet : M0.det ≠ 0) (y : Fin n → ℤ) :
    y ∈ congruenceKernel (baseQuery M0 t' h).D (baseQuery M0 t' h).H ↔ ∃ x, y = M0.mulVec x :=
  kernel_iff M0 M0.adjugate _ M0.det hdet (Matrix.adjugate_mul M0) (Matrix.mul_adjugate M0)
    (fun r j => Int.emod_emod_of_dvd _ (dvd_refl _)) y
theorem Sdiag_det {n : ℕ} (i : Fin n) (k : ℕ) : (Sdiag i k).det = 2^k := by
  unfold Sdiag
  rw [Matrix.det_diagonal]
  rw [Finset.prod_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · simp
theorem bit_kernel {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (h : ℕ) (i : Fin n)
    (k : ℕ) (s : ℤ) (hdet : M0.det ≠ 0) (y : Fin n → ℤ) :
    y ∈ congruenceKernel (bitQuery M0 t' h i k s).D (bitQuery M0 t' h i k s).H ↔
      ∃ x, y = (M0 * Sdiag i k).mulVec x := by
  have hD : (2^k * M0.det).natAbs = 2^k * M0.det.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
  have hd : (2:ℤ)^k * M0.det ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet
  have hcs : cdiag i k * Sdiag i k = (2:ℤ)^k • 1 := by
    unfold cdiag Sdiag
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab; by_cases hai : a = i <;> simp [hai]
    · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
  have hsc : Sdiag i k * cdiag i k = (2:ℤ)^k • 1 := by
    unfold cdiag Sdiag
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab; by_cases hai : a = i <;> simp [hai]
    · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
  have hGM : (cdiag i k * M0.adjugate) * (M0 * Sdiag i k) = ((2:ℤ)^k * M0.det) • 1 := by
    calc (cdiag i k * M0.adjugate) * (M0 * Sdiag i k)
        = cdiag i k * (M0.adjugate * M0) * Sdiag i k := by simp only [Matrix.mul_assoc]
      _ = M0.det • (cdiag i k * Sdiag i k) := by
          rw [Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = _ := by rw [hcs, smul_smul, mul_comm]
  have hMG : (M0 * Sdiag i k) * (cdiag i k * M0.adjugate) = ((2:ℤ)^k * M0.det) • 1 := by
    calc (M0 * Sdiag i k) * (cdiag i k * M0.adjugate)
        = M0 * (Sdiag i k * cdiag i k) * M0.adjugate := by simp only [Matrix.mul_assoc]
      _ = (2:ℤ)^k • (M0 * M0.adjugate) := by
          rw [hsc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = _ := by rw [Matrix.mul_adjugate, smul_smul]
  have key := kernel_iff (M0 * Sdiag i k) (cdiag i k * M0.adjugate)
    (bitQuery M0 t' h i k s).H ((2:ℤ)^k * M0.det) hd hGM hMG ?_ y
  · rw [hD] at key; exact key
  · intro r j
    rw [hD]
    change ((if r = i then 1 else 2 ^ k) * M0.adjugate r j) % (((2 ^ k * M0.det.natAbs : ℕ)) : ℤ) %
      (((2 ^ k * M0.det.natAbs : ℕ)) : ℤ) = _
    rw [Int.emod_emod_of_dvd _ (dvd_refl _)]
    congr 1
    unfold cdiag
    rw [Matrix.diagonal_mul]
theorem base_cand_iff {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (h : ℕ)
    (hdet : M0.det ≠ 0) :
    Nonempty (candidateVectors (baseQuery M0 t' h)) ↔ ∃ x, InBox h (t' - M0.mulVec x) := by
  constructor
  · rintro ⟨⟨y, hy, hb⟩⟩
    obtain ⟨x, rfl⟩ := (base_kernel M0 t' h hdet y).1 hy
    exact ⟨x, fun r => hb r⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨M0.mulVec x, (base_kernel M0 t' h hdet _).2 ⟨x, rfl⟩, fun r => hx r⟩⟩
theorem bit_cand_iff {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (h : ℕ) (i : Fin n)
    (k : ℕ) (s : ℤ) (hdet : M0.det ≠ 0) :
    Nonempty (candidateVectors (bitQuery M0 t' h i k s)) ↔
      ∃ x, InBox h (fun r => t' r - s * M0 r i - (M0 * Sdiag i k).mulVec x r) := by
  constructor
  · rintro ⟨⟨y, hy, hb⟩⟩
    obtain ⟨x, rfl⟩ := (bit_kernel M0 t' h i k s hdet y).1 hy
    exact ⟨x, fun r => hb r⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨(M0 * Sdiag i k).mulVec x, (bit_kernel M0 t' h i k s hdet _).2 ⟨x, rfl⟩,
      fun r => hx r⟩⟩
theorem base_valid {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (h : ℕ)
    (hn : 0 < n) (hD : 2 ≤ M0.det.natAbs) (h1 : 1 ≤ h) (hh : h ≤ hmax n) :
    (baseQuery M0 t' h).Valid := by
  refine ⟨hn, hn, h1, hD, fun q hq => moduli_ge_two hq, moduli_pairwise n,
    pow_hmax_le n hh, fun r j => ⟨?_, ?_⟩⟩
  · exact Int.emod_nonneg _ (by omega)
  · exact Int.emod_lt_of_pos _ (by omega)
theorem bit_valid {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (h : ℕ) (i : Fin n)
    (k : ℕ) (s : ℤ) (hD : 1 ≤ M0.det.natAbs) (hk : 1 ≤ k) (h1 : 1 ≤ h) (hh : h ≤ hmax n) :
    (bitQuery M0 t' h i k s).Valid := by
  have hn : 0 < n := Fin.pos i
  have h2 : 2 ≤ 2 ^ k * M0.det.natAbs := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    calc 2 ≤ 2 ^ k := this
      _ ≤ 2 ^ k * M0.det.natAbs := Nat.le_mul_of_pos_right _ hD
  refine ⟨hn, hn, h1, h2, fun q hq => moduli_ge_two hq, moduli_pairwise n,
    pow_hmax_le n hh, fun r j => ⟨?_, ?_⟩⟩
  · exact Int.emod_nonneg _ (by omega)
  · exact Int.emod_lt_of_pos _ (by omega)
theorem zVec_eq_zero {n : ℕ} (y : Fin n → ℤ) (h : zVec y = 0) : y = 0 := by
  funext i
  have := congrArg (fun v : E n => v i) h
  simpa [zVec] using this
theorem thin_of_kernel (a : Params) (M0 M S : Matrix (Fin a.m) (Fin a.m) ℤ) (hMS : M = M0 * S)
    (hMdet : M.det ≠ 0) (hn : 0 < a.m)
    (hker : ∀ y : Fin a.m → ℤ, y ∈ congruenceKernel a.D a.H ↔ ∃ x, y = M.mulVec x)
    (hlt : (a.m:ℝ)^(3/2:ℝ) * a.pmax * ((2:ℝ)^a.h - 1)/2 <
      RegevLWE.SmoothingLB.lambda1 (zLattice M0)) : IsThin a := by
  unfold IsThin
  refine lt_of_lt_of_le hlt (lambda1_anti _ _ ?_ ?_)
  · rw [congruenceLattice, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := (hker y).1 hy
    rw [hMS, ← Matrix.mulVec_mulVec]
    exact zVec_mulVec_mem M0 _
  · refine ⟨zVec (M.mulVec (Pi.single ⟨0, hn⟩ 1)), Submodule.subset_span ⟨_, (hker _).2 ⟨_, rfl⟩, rfl⟩, ?_⟩
    intro h0
    have := mulVec_eq_zero M hMdet _ (zVec_eq_zero _ h0)
    have := congrFun this ⟨0, hn⟩
    simp at this
theorem base_thin {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (h : ℕ)
    (hdet : M0.det ≠ 0) (hn : 0 < n)
    (hlt : (n:ℝ)^(3/2:ℝ) * ((moduli n).foldl max 0 : ℕ) * ((2:ℝ)^h - 1)/2 <
      RegevLWE.SmoothingLB.lambda1 (zLattice M0)) : IsThin (baseQuery M0 t' h) :=
  thin_of_kernel (baseQuery M0 t' h) M0 M0 1 (Matrix.mul_one M0).symm hdet hn
    (fun y => base_kernel M0 t' h hdet y) hlt
theorem bit_thin {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (h : ℕ) (i : Fin n)
    (k : ℕ) (s : ℤ) (hdet : M0.det ≠ 0)
    (hlt : (n:ℝ)^(3/2:ℝ) * ((moduli n).foldl max 0 : ℕ) * ((2:ℝ)^h - 1)/2 <
      RegevLWE.SmoothingLB.lambda1 (zLattice M0)) : IsThin (bitQuery M0 t' h i k s) := by
  have hdet' : (M0 * Sdiag i k).det ≠ 0 := by
    rw [Matrix.det_mul, Sdiag_det]; exact mul_ne_zero hdet (pow_ne_zero _ (by norm_num))
  exact thin_of_kernel (bitQuery M0 t' h i k s) M0 (M0 * Sdiag i k) (Sdiag i k) rfl hdet'
    (Fin.pos i) (fun y => bit_kernel M0 t' h i k s hdet y) hlt
end ChvatalOneHard398.SAT.Dec
namespace ChvatalOneHard398.SAT.Dec
open ChvatalOneHard398.SAT
open scoped BigOperators
theorem pow_split' (h : ℕ) (hh : 1 ≤ h) : (2:ℤ)^h = 2 * 2^(h-1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  simp [pow_succ]; ring
theorem pmax_ge_two' (a : Params) (ha : a.Valid) : 2 ≤ a.pmax := by
  obtain ⟨_, _, hh, _, hp2, _, hprod, _⟩ := ha
  have hne : a.p ≠ [] := by
    intro h
    have h1 : a.prod = 1 := by simp [Params.prod, h]
    have : 2 ≤ 2 ^ a.h := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a.h := Nat.pow_le_pow_right (by norm_num) hh
    omega
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil a.p hne
  exact le_trans (hp2 q hq) ((le_foldl_max' a.p 0).2 q hq)
theorem cand_subsingleton (a : Params) (ha : a.Valid) (hthin : IsThin a) :
    Subsingleton (candidateVectors a) := by
  constructor
  rintro ⟨y, hy, hby⟩ ⟨y', hy', hby'⟩
  by_contra hne
  have hne' : y ≠ y' := fun h => hne (by subst h; rfl)
  set d : Fin a.m → ℤ := fun i => y i - y' i with hd
  have hdk : d ∈ congruenceKernel a.D a.H := by
    have := (congruenceKernel a.D a.H).sub_mem hy hy'
    convert this using 1
    funext i; rfl
  have hdne : d ≠ 0 := by
    intro h0; apply hne'; funext i; have := congrFun h0 i; simp [d] at this; linarith
  have hbound : ∀ i, |(d i : ℝ)| ≤ (2:ℝ)^a.h - 1 := by
    intro i
    obtain ⟨_, _, hh, _⟩ := ha
    have hp := pow_split' a.h hh
    have h1 := hby i; have h2 := hby' i
    have : |d i| ≤ 2 ^ a.h - 1 := by
      rw [abs_le]; constructor <;> simp only [d] <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hc : ((|d i| : ℤ) : ℝ) ≤ (((2:ℤ) ^ a.h - 1 : ℤ) : ℝ) := by exact_mod_cast this
    simpa using hc
  have hmem : zVec d ∈ congruenceLattice a.D a.H :=
    Submodule.subset_span ⟨d, hdk, rfl⟩
  have hzne : zVec d ≠ 0 := fun h0 => hdne (zVec_eq_zero d h0)
  have hlam := lambda1_le_norm _ _ hmem hzne
  have hm : 1 ≤ a.m := ha.1
  have hpm := pmax_ge_two' a ha
  have hnorm : ‖zVec d‖ ≤ Real.sqrt a.m * ((2:ℝ)^a.h - 1) := by
    rw [EuclideanSpace.norm_eq]
    have hH : 0 ≤ (2:ℝ)^a.h - 1 := by
      have : (1:ℝ) ≤ 2^a.h := one_le_pow₀ (by norm_num)
      linarith
    rw [show Real.sqrt a.m * ((2:ℝ)^a.h - 1) = Real.sqrt (a.m * ((2:ℝ)^a.h - 1)^2) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hH]]
    apply Real.sqrt_le_sqrt
    calc ∑ i, ‖(zVec d) i‖ ^ 2 ≤ ∑ _i : Fin a.m, ((2:ℝ)^a.h - 1)^2 := by
          apply Finset.sum_le_sum; intro i _
          have := hbound i
          simp only [zVec, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = a.m * ((2:ℝ)^a.h - 1)^2 := by simp
  have hthin' := hthin
  unfold IsThin at hthin'
  have hH1 : 1 ≤ (2:ℝ)^a.h - 1 := by
    have : (2:ℝ) ≤ 2^a.h := by
      calc (2:ℝ) = 2^1 := by norm_num
        _ ≤ 2^a.h := pow_le_pow_right₀ (by norm_num) ha.2.2.1
    linarith
  have hmR : (1:ℝ) ≤ a.m := by exact_mod_cast hm
  have hsq : Real.sqrt a.m ≤ (a.m : ℝ) ^ (3/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hmR (by norm_num)
  have hpmR : (2:ℝ) ≤ a.pmax := by exact_mod_cast hpm
  have : Real.sqrt a.m * ((2:ℝ)^a.h - 1) ≤ (a.m:ℝ) ^ (3/2 : ℝ) * a.pmax * ((2:ℝ)^a.h-1) / 2 := by
    have h0 : 0 ≤ Real.sqrt a.m := Real.sqrt_nonneg _
    have h3 : 0 ≤ (a.m:ℝ) ^ (3/2 : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsq (show 0 ≤ (2:ℝ)^a.h - 1 by linarith),
      mul_le_mul_of_nonneg_left hpmR (mul_nonneg h3 (show 0 ≤ (2:ℝ)^a.h - 1 by linarith))]
  linarith
theorem base_unique {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (h : ℕ)
    (hdet : M0.det ≠ 0) (hval : (baseQuery M0 t' h).Valid) (hthin : IsThin (baseQuery M0 t' h))
    (x x' : Fin n → ℤ) (hx : InBox h (t' - M0.mulVec x)) (hx' : InBox h (t' - M0.mulVec x')) :
    x = x' := by
  have hs := cand_subsingleton _ hval hthin
  have := congrArg Subtype.val (hs.allEq
    (⟨M0.mulVec x, (base_kernel M0 t' h hdet _).2 ⟨x, rfl⟩, fun r => hx r⟩ :
      candidateVectors (baseQuery M0 t' h))
    ⟨M0.mulVec x', (base_kernel M0 t' h hdet _).2 ⟨x', rfl⟩, fun r => hx' r⟩)
  exact mulVec_inj M0 hdet x x' this
theorem bit_answer {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (h : ℕ) (i : Fin n)
    (k : ℕ) (s : ℤ) (ystar : Fin n → ℤ) (hbox : InBox h (t' - M0.mulVec ystar))
    (huniq : ∀ x, InBox h (t' - M0.mulVec x) → x = ystar) :
    (∃ x, InBox h (fun r => t' r - s * M0 r i - (M0 * Sdiag i k).mulVec x r)) ↔
      (2:ℤ)^k ∣ ystar i - s := by
  have hexp : ∀ x : Fin n → ℤ, (fun r => t' r - s * M0 r i - (M0 * Sdiag i k).mulVec x r) =
      t' - M0.mulVec ((Sdiag i k).mulVec x + Pi.single i s) := by
    intro x
    funext r
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_add]
    simp only [Pi.sub_apply, Pi.add_apply]
    have : M0.mulVec (Pi.single i s) r = M0 r i * s := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [this]; ring
  have hSx : ∀ x : Fin n → ℤ, (Sdiag i k).mulVec x = fun r => (if r = i then (2:ℤ)^k else 1) * x r := by
    intro x; funext r; simp [Sdiag, Matrix.mulVec_diagonal]
  constructor
  · rintro ⟨x, hx⟩
    rw [hexp] at hx
    have := huniq _ hx
    refine ⟨x i, ?_⟩
    rw [← this, hSx]
    simp
  · rintro ⟨c, hc⟩
    refine ⟨fun r => if r = i then c else ystar r, ?_⟩
    rw [hexp]
    convert hbox using 3
    funext r
    rw [hSx]
    by_cases hr : r = i
    · subst hr; simp; linarith
    · simp [hr]
end ChvatalOneHard398.SAT.Dec
namespace ChvatalOneHard398.SAT.Dec
open ChvatalOneHard398.SAT
variable {I Q O : Type}
theorem run_mono (A : OracleAlg I Q O) (orc : Q → Bool) (x : I) :
    ∀ k (hist : List Bool) (v : O), (oracleRun A orc x k hist).output = some v →
      ∀ k', k ≤ k' → (oracleRun A orc x k' hist).output = some v := by
  intro k
  induction k with
  | zero => intro hist v h; simp [oracleRun] at h
  | succ k ih =>
    intro hist v h k' hk'
    obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
    simp only [oracleRun] at h ⊢
    cases hn : A.next (x, hist) with
    | inr out => rw [hn] at h; simpa using h
    | inl q =>
      rw [hn] at h
      exact ih _ v h k'' (by omega)
theorem run_of_trace (A : OracleAlg I Q O) (orc : Q → Bool) (x : I) (ans : ℕ → Bool) (J : ℕ)
    (v : O)
    (hq : ∀ j < J, ∃ q, A.next (x, (List.range j).map ans) = .inl q ∧ orc q = ans j)
    (hv : A.next (x, (List.range J).map ans) = .inr v) :
    ∀ k, J < k → (oracleRun A orc x k []).output = some v := by
  have key : ∀ d, ∀ j, j + d = J → ∀ k, d < k →
      (oracleRun A orc x k ((List.range j).map ans)).output = some v := by
    intro d
    induction d with
    | zero =>
      intro j hj k hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_zero] at hj
      subst hj
      simp only [oracleRun, hv]
    | succ d ih =>
      intro j hj k hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨q, hnq, horc⟩ := hq j (by omega)
      simp only [oracleRun, hnq]
      have : (List.range j).map ans ++ [orc q] = (List.range (j+1)).map ans := by
        rw [List.range_succ, List.map_append, horc]; rfl
      rw [this]
      exact ih (j+1) (by omega) k' (by omega)
  intro k hk
  simpa using key J 0 (by omega) k hk
theorem run_terminates (A : OracleAlg I Q O) (orc : Q → Bool) (x : I) (μ : List Bool → ℕ)
    (hμ : ∀ hist q, A.next (x, hist) = .inl q → ∀ b, μ (hist ++ [b]) < μ hist) :
    ∀ k hist, μ hist < k → ∃ v, (oracleRun A orc x k hist).output = some v := by
  intro k
  induction k with
  | zero => intro hist h; omega
  | succ k ih =>
    intro hist h
    simp only [oracleRun]
    cases hn : A.next (x, hist) with
    | inr out => exact ⟨out, rfl⟩
    | inl q =>
      have := hμ hist q hn (orc q)
      exact ih _ (by omega)
theorem run_queries (A : OracleAlg I Q O) (orc : Q → Bool) (x : I) :
    ∀ k hist, ∀ F ∈ (oracleRun A orc x k hist).queries, ∃ hist', A.next (x, hist') = .inl F := by
  intro k
  induction k with
  | zero => intro hist F hF; simp [oracleRun] at hF
  | succ k ih =>
    intro hist F hF
    simp only [oracleRun] at hF
    cases hn : A.next (x, hist) with
    | inr out => rw [hn] at hF; simp at hF
    | inl q =>
      rw [hn] at hF
      simp only [List.mem_cons] at hF
      rcases hF with rfl | hF
      · exact ⟨hist, hn⟩
      · exact ih _ F hF
end ChvatalOneHard398.SAT.Dec
namespace ChvatalOneHard398.SAT.Dec
open ChvatalOneHard398.SAT
open scoped BigOperators
def ansSeq {n : ℕ} (h0 W : ℕ) (d : Fin n → ℕ) (j : ℕ) : Bool :=
  if j + 1 < h0 then false else if j + 1 = h0 then true else
  if hq : (j - h0) / W < n then
    decide (d ⟨(j - h0) / W, hq⟩ % 2 ^ ((j - h0) % W + 1) = d ⟨(j - h0) / W, hq⟩ % 2 ^ ((j - h0) % W))
  else false
theorem digit_sum (d : ℕ) : ∀ L, (∑ l ∈ Finset.range L,
    (if d % 2 ^ (l+1) = d % 2 ^ l then (0:ℤ) else (2:ℤ) ^ l)) = ((d % 2 ^ L : ℕ) : ℤ) := by
  intro L
  induction L with
  | zero => simp [Nat.mod_one]
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    have hm := Nat.mod_pow_succ (x := d) (b := 2) (k := L)
    have h2 : d / 2 ^ L % 2 = 0 ∨ d / 2 ^ L % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases h2 with h2 | h2
    · rw [h2, mul_zero, add_zero] at hm
      rw [if_pos hm, hm]; simp
    · rw [h2, mul_one] at hm
      have hne : d % 2 ^ (L+1) ≠ d % 2 ^ L := by
        rw [hm]; have := Nat.two_pow_pos L; omega
      rw [if_neg hne, hm]; push_cast; ring
theorem dvd_iff_mod_eq (d l : ℕ) :
    (2:ℤ) ^ (l+1) ∣ (d:ℤ) - ((d % 2 ^ l : ℕ) : ℤ) ↔ d % 2 ^ (l+1) = d % 2 ^ l := by
  have hdm : (d:ℤ) - ((d % 2 ^ l : ℕ) : ℤ) = (2:ℤ)^l * ((d / 2^l : ℕ) : ℤ) := by
    have := Nat.div_add_mod d (2^l)
    have h' : ((2^l * (d / 2^l) + d % 2^l : ℕ) : ℤ) = (d : ℤ) := by rw [this]
    push_cast at h' ⊢; linarith
  rw [hdm, pow_succ, mul_dvd_mul_iff_left (by positivity)]
  have hm := Nat.mod_pow_succ (x := d) (b := 2) (k := l)
  constructor
  · intro h
    have : (2:ℕ) ∣ d / 2^l := by exact_mod_cast h
    rw [hm, Nat.dvd_iff_mod_eq_zero.1 this, mul_zero, add_zero]
  · intro h
    rw [hm] at h
    have h0 : 2 ^ l * (d / 2 ^ l % 2) = 0 := by omega
    have : d / 2 ^ l % 2 = 0 := by
      rcases Nat.mul_eq_zero.1 h0 with h | h
      · exact absurd h (by positivity)
      · exact h
    have : (2:ℕ) ∣ d / 2^l := Nat.dvd_of_mod_eq_zero this
    exact_mod_cast this
theorem prefix_low {n : ℕ} (h0 W : ℕ) (d : Fin n → ℕ) (j : ℕ) (hj : j + 1 ≤ h0) :
    (List.range j).map (ansSeq h0 W d) = List.replicate j false := by
  apply List.ext_getElem (by simp)
  intro m h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
  simp at h1
  unfold ansSeq; rw [if_pos (by omega)]
theorem prefix_high {n : ℕ} (h0 W : ℕ) (d : Fin n → ℕ) (j : ℕ) (h0pos : 1 ≤ h0) (hj : h0 ≤ j) :
    (List.range j).map (ansSeq h0 W d) = List.replicate (h0 - 1) false ++
      true :: (List.range (j - h0)).map (fun q => ansSeq h0 W d (h0 + q)) := by
  have hj' : j = (h0 - 1) + ((j - h0) + 1) := by omega
  conv_lhs => rw [hj']
  rw [List.range_add, List.map_append, prefix_low h0 W d (h0 - 1) (by omega)]
  congr 1
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons, List.map_map]
  congr 1
  · unfold ansSeq; rw [if_neg (by omega), if_pos (by omega)]
  · apply List.map_congr_left
    intro q _
    simp only [Function.comp]
    congr 1; omega
theorem findIdx_rep (m : ℕ) (L : List Bool) :
    (List.replicate m false ++ true :: L).findIdx id = m := by
  induction m with
  | zero => simp [List.findIdx_cons]
  | succ m ih => simp [List.replicate_succ, List.findIdx_cons, ih]
theorem drop_rep (m : ℕ) (L : List Bool) :
    (List.replicate m false ++ true :: L).drop (m + 1) = L := by
  induction m with
  | zero => simp
  | succ m ih => simpa [List.replicate_succ] using ih
theorem core_base {n : ℕ} (B' : Matrix (Fin n) (Fin n) ℚ) (v0 : Fin n → ℚ)
    (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (H B j : ℕ) (hD : 2 ≤ M0.det.natAbs)
    (hj : j < H) :
    coreLarge B' v0 M0 t' H B (List.replicate j false) =
      .inl (latticeFormula (baseQuery M0 t' (j+1))) := by
  unfold coreLarge
  rw [if_neg (by omega)]
  have : (List.replicate j false).findIdx id = (List.replicate j false).length :=
    List.findIdx_eq_length_of_false (by simp)
  rw [if_pos this, if_pos (by simpa using hj)]
  simp
theorem core_bit {n : ℕ} (B' : Matrix (Fin n) (Fin n) ℚ) (v0 : Fin n → ℚ)
    (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (H B m : ℕ) (R : List Bool)
    (hD : 2 ≤ M0.det.natAbs) (hm : m < H) (hR : R.length < n * (B + 1)) :
    coreLarge B' v0 M0 t' H B (List.replicate m false ++ true :: R) =
      .inl (latticeFormula (bitQuery M0 t' (m+1) ⟨R.length / (B + 1), div_lt_of_lt_mul' hR⟩
        (R.length % (B + 1) + 1)
        (-(2:ℤ) ^ B + bitSum R (R.length / (B + 1) * (B + 1)) (R.length % (B + 1))))) := by
  unfold coreLarge
  rw [if_neg (by omega)]
  have hf := findIdx_rep m R
  have hne : (List.replicate m false ++ true :: R).findIdx id ≠
      (List.replicate m false ++ true :: R).length := by rw [hf]; simp
  rw [if_neg hne]
  rw [if_pos (by rw [hf]; exact hm)]
  simp only [hf, drop_rep]
  rw [dif_pos hR]
theorem core_out {n : ℕ} (B' : Matrix (Fin n) (Fin n) ℚ) (v0 : Fin n → ℚ)
    (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (H B m : ℕ) (R : List Bool)
    (hD : 2 ≤ M0.det.natAbs) (hm : m < H) (hR : ¬ R.length < n * (B + 1)) :
    coreLarge B' v0 M0 t' H B (List.replicate m false ++ true :: R) =
      .inr (outVec B' v0 (fun r => -(2:ℤ) ^ B + bitSum R (r.1 * (B + 1)) (B + 1))) := by
  unfold coreLarge
  rw [if_neg (by omega)]
  have hf := findIdx_rep m R
  have hne : (List.replicate m false ++ true :: R).findIdx id ≠
      (List.replicate m false ++ true :: R).length := by rw [hf]; simp
  rw [if_neg hne]
  rw [if_pos (by rw [hf]; exact hm)]
  simp only [hf, drop_rep]
  rw [dif_neg hR]
theorem bitSum_ans {n : ℕ} (h0 W : ℕ) (d : Fin n → ℕ) (q : ℕ) (r : Fin n) (L : ℕ)
    (hL : L ≤ W) (hq : r.1 * W + L ≤ q) :
    bitSum ((List.range q).map (fun q' => ansSeq h0 W d (h0 + q'))) (r.1 * W) L =
      ((d r % 2 ^ L : ℕ) : ℤ) := by
  rw [← digit_sum]
  unfold bitSum
  apply Finset.sum_congr rfl
  intro l hl
  simp only [Finset.mem_range] at hl
  have hlt : r.1 * W + l < q := by omega
  have hg : ((List.range q).map (fun q' => ansSeq h0 W d (h0 + q'))).getD (r.1 * W + l) false =
      ansSeq h0 W d (h0 + (r.1 * W + l)) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
    simp
  rw [hg]
  have hW : 0 < W := by omega
  have hdiv : (h0 + (r.1 * W + l) - h0) / W = r.1 := by
    rw [show h0 + (r.1 * W + l) - h0 = l + W * r.1 by ring_nf; omega]
    rw [Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt (by omega)]; simp
  have hmod : (h0 + (r.1 * W + l) - h0) % W = l := by
    rw [show h0 + (r.1 * W + l) - h0 = l + W * r.1 by ring_nf; omega]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hrn : (h0 + (r.1 * W + l) - h0) / W < n := by rw [hdiv]; exact r.2
  have hfin : (⟨(h0 + (r.1 * W + l) - h0) / W, hrn⟩ : Fin n) = r := Fin.ext hdiv
  have hans : ansSeq h0 W d (h0 + (r.1 * W + l)) = decide (d r % 2 ^ (l + 1) = d r % 2 ^ l) := by
    unfold ansSeq
    simp only [show ¬ (h0 + (r.1 * W + l) + 1 < h0) by omega,
      show ¬ (h0 + (r.1 * W + l) + 1 = h0) by omega, if_false]
    rw [dif_pos hrn, hfin, hmod]
  rw [hans]
  by_cases he : d r % 2 ^ (l + 1) = d r % 2 ^ l <;> simp [he]
end ChvatalOneHard398.SAT.Dec
namespace ChvatalOneHard398.SAT.Dec
open ChvatalOneHard398.SAT
open scoped BigOperators
theorem orc_iff (orc : Formula → Bool) (horc : CorrectOracle ThinQuery orc)
    (hP16 : ∀ a : Params, a.Valid → Nonempty (assignments (latticeFormula a) ≃ candidateVectors a))
    (a : Params) (hv : a.Valid) (ht : IsThin a) :
    orc (latticeFormula a) = true ↔ Nonempty (candidateVectors a) := by
  rw [horc _ ⟨a, hv, rfl, ht⟩]
  obtain ⟨e⟩ := hP16 a hv
  constructor
  · rintro ⟨σ, hσ⟩; exact ⟨e ⟨σ, hσ⟩⟩
  · rintro ⟨c⟩; exact ⟨(e.symm c).1, (e.symm c).2⟩
theorem trace_large {n : ℕ} (hn : 0 < n) (B' : Matrix (Fin n) (Fin n) ℚ) (v0 : Fin n → ℚ)
    (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (B : ℕ) (orc : Formula → Bool)
    (hP16 : ∀ a : Params, a.Valid → Nonempty (assignments (latticeFormula a) ≃ candidateVectors a))
    (horc : CorrectOracle ThinQuery orc)
    (hD : 2 ≤ M0.det.natAbs)
    (ystar : Fin n → ℤ) (hstar : ℕ) (h1 : 1 ≤ hstar) (hH : hstar ≤ hmax n)
    (hlt : ∀ h ≤ hstar, (n:ℝ)^(3/2:ℝ) * ((moduli n).foldl max 0 : ℕ) * ((2:ℝ)^h - 1)/2 <
      RegevLWE.SmoothingLB.lambda1 (zLattice M0))
    (hbox : InBox hstar (t' - M0.mulVec ystar))
    (hy : ∀ r, 0 ≤ ystar r + 2^B ∧ ystar r + 2^B < 2^(B+1))
    (A : OracleAlg BDDInput Formula (List ℚ)) (x : BDDInput)
    (hA : ∀ hist, A.next (x, hist) = coreLarge B' v0 M0 t' (hmax n) B hist) :
    ∃ J, J ≤ hmax n + n * (B+1) ∧
      ∀ k, J < k → (oracleRun A orc x k []).output = some (outVec B' v0 ystar) := by
  classical
  have hdet : M0.det ≠ 0 := by intro h; rw [h] at hD; simp at hD
  have hvb : ∀ h, 1 ≤ h → h ≤ hmax n → (baseQuery M0 t' h).Valid :=
    fun h a b => base_valid M0 t' h hn hD a b
  have huniq_star : ∀ x, InBox hstar (t' - M0.mulVec x) → x = ystar := fun x hx =>
    base_unique M0 t' hstar hdet (hvb hstar h1 hH) (base_thin M0 t' hstar hdet hn (hlt hstar le_rfl))
      x ystar hx hbox
  have hex : ∃ h, 1 ≤ h ∧ ∃ x, InBox h (t' - M0.mulVec x) := ⟨hstar, h1, ystar, hbox⟩
  set h0 := Nat.find hex with hh0
  obtain ⟨h0pos, x0, hx0⟩ := Nat.find_spec hex
  have h0le : h0 ≤ hstar := Nat.find_min' hex ⟨h1, ystar, hbox⟩
  have hx0eq : x0 = ystar := huniq_star x0 (hx0.mono h0le)
  have hbox0 : InBox h0 (t' - M0.mulVec ystar) := hx0eq ▸ hx0
  have huniq0 : ∀ x, InBox h0 (t' - M0.mulVec x) → x = ystar :=
    fun x hx => huniq_star x (hx.mono h0le)
  have hmin : ∀ h, 1 ≤ h → h < h0 → ¬ ∃ x, InBox h (t' - M0.mulVec x) :=
    fun h hh hlt' hex' => Nat.find_min hex hlt' ⟨hh, hex'⟩
  set W := B + 1 with hW
  have hnW : n * W = n * (B + 1) := rfl
  set d : Fin n → ℕ := fun r => (ystar r + 2^B).toNat with hd
  have hdz : ∀ r, ((d r : ℕ) : ℤ) = ystar r + 2^B := fun r => Int.toNat_of_nonneg (hy r).1
  have hdlt : ∀ r, d r < 2^W := by
    intro r
    have h := (hy r).2
    rw [← hdz r] at h
    exact_mod_cast h
  refine ⟨h0 + n * W, by
    have := Nat.mul_le_mul_left n (le_refl W); omega, ?_⟩
  apply run_of_trace A orc x (ansSeq h0 W d) (h0 + n * W) _
  · intro j hj
    by_cases hjl : j + 1 ≤ h0
    · rw [prefix_low h0 W d j hjl]
      refine ⟨latticeFormula (baseQuery M0 t' (j+1)), ?_, ?_⟩
      · rw [hA]; exact core_base B' v0 M0 t' (hmax n) B j hD (by omega)
      · have hv := hvb (j+1) (by omega) (by omega)
        have ht := base_thin M0 t' (j+1) hdet hn (hlt (j+1) (by omega))
        rw [Bool.eq_iff_iff, orc_iff orc horc hP16 _ hv ht, base_cand_iff _ _ _ hdet]
        unfold ansSeq
        by_cases hlt1 : j + 1 < h0
        · rw [if_pos hlt1]
          simp only [Bool.false_eq_true, iff_false]
          exact hmin (j+1) (by omega) hlt1
        · rw [if_neg hlt1, if_pos (by omega)]
          simp only [iff_true]
          exact ⟨ystar, by rw [show j + 1 = h0 by omega]; exact hbox0⟩
    · push_neg at hjl
      rw [prefix_high h0 W d j h0pos (by omega)]
      set R := (List.range (j - h0)).map (fun q => ansSeq h0 W d (h0 + q)) with hR
      have hRl : R.length = j - h0 := by simp [hR]
      have hRlt : R.length < n * (B + 1) := by rw [hRl]; omega
      have hm : h0 - 1 + 1 = h0 := by omega
      refine ⟨latticeFormula (bitQuery M0 t' (h0 - 1 + 1)
        ⟨R.length / (B + 1), div_lt_of_lt_mul' hRlt⟩ (R.length % (B + 1) + 1)
        (-(2:ℤ) ^ B + bitSum R (R.length / (B + 1) * (B + 1)) (R.length % (B + 1)))), ?_, ?_⟩
      · rw [hA]; exact core_bit B' v0 M0 t' (hmax n) B (h0 - 1) R hD (by omega) hRlt
      · rw [hm]
        set i : Fin n := ⟨R.length / (B + 1), div_lt_of_lt_mul' hRlt⟩ with hi
        set l := R.length % (B + 1) with hl
        have hsum : bitSum R (R.length / (B + 1) * (B + 1)) l = ((d i % 2 ^ l : ℕ) : ℤ) := by
          have := bitSum_ans h0 W d (j - h0) i l (by rw [hl]; exact (Nat.mod_lt _ (by omega)).le)
            (by rw [hl, ← hRl]; exact (Nat.div_add_mod' _ _).le)
          simpa [hR, hi] using this
        rw [hsum]
        have hv := bit_valid M0 t' h0 i (l+1) (-(2:ℤ)^B + ((d i % 2 ^ l : ℕ) : ℤ))
          (by omega) (by omega) h0pos (le_trans h0le hH)
        have ht := bit_thin M0 t' h0 i (l+1) (-(2:ℤ)^B + ((d i % 2 ^ l : ℕ) : ℤ)) hdet
          (hlt h0 h0le)
        rw [Bool.eq_iff_iff, orc_iff orc horc hP16 _ hv ht, bit_cand_iff _ _ _ _ _ _ hdet,
          bit_answer M0 t' h0 i (l+1) _ ystar hbox0 huniq0]
        have e1 : ystar i - (-(2:ℤ)^B + ((d i % 2 ^ l : ℕ) : ℤ)) =
            ((d i : ℕ) : ℤ) - ((d i % 2 ^ l : ℕ) : ℤ) := by rw [hdz i]; ring
        rw [e1, dvd_iff_mod_eq]
        have hans : ansSeq h0 W d j = decide (d i % 2 ^ (l + 1) = d i % 2 ^ l) := by
          unfold ansSeq
          rw [if_neg (by omega), if_neg (by omega)]
          have hq : (j - h0) / W < n := by rw [← hRl]; exact i.2
          rw [dif_pos hq]
          have : (⟨(j - h0) / W, hq⟩ : Fin n) = i := by
            apply Fin.ext; simp [hi, hRl, hW]
          rw [this, show (j - h0) % W = l by rw [hl, hRl]]
        rw [hans]
        simp
  · rw [prefix_high h0 W d (h0 + n * W) h0pos (by omega)]
    set R := (List.range (h0 + n * W - h0)).map (fun q => ansSeq h0 W d (h0 + q)) with hR
    have hRl : R.length = n * W := by simp [hR]
    have hRlt : ¬ R.length < n * (B + 1) := by rw [hRl]; omega
    rw [hA, core_out B' v0 M0 t' (hmax n) B (h0 - 1) R hD (by omega) hRlt]
    congr 2
    funext r
    have := bitSum_ans h0 W d (h0 + n * W - h0) r W le_rfl (by
      have := Nat.mul_le_mul_right W (show r.1 + 1 ≤ n from r.2); rw [add_mul, one_mul] at this
      omega)
    rw [hR] at *
    rw [this, Nat.mod_eq_of_lt (hdlt r), hdz r]
    ring
end ChvatalOneHard398.SAT.Dec
namespace ChvatalOneHard398.SAT.Dec
open ChvatalOneHard398.SAT
open scoped BigOperators
theorem coeffs_of_mem {n : ℕ} (B' : Matrix (Fin n) (Fin n) ℚ) (v : E n) (hv : v ∈ qLattice B') :
    ∃ y : Fin n → ℤ, v = WithLp.toLp 2 (fun i => ∑ j, (B' i j : ℝ) * (y j : ℝ)) := by
  unfold qLattice lattice at hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hv
  refine ⟨c, ?_⟩
  rw [← hc]; ext i; simp [mul_comm]
theorem zVec_single {n : ℕ} (i : Fin n) : zVec (Pi.single i (1:ℤ)) = EuclideanSpace.single i (1:ℝ) := by
  ext j; by_cases h : j = i <;> simp [zVec, Pi.single_apply, h]
theorem det_ge_two {n : ℕ} (hn : 0 < n) (M0 : Matrix (Fin n) (Fin n) ℤ) (hdet : M0.det ≠ 0)
    (hlam : 1 < RegevLWE.SmoothingLB.lambda1 (zLattice M0)) : 2 ≤ M0.det.natAbs := by
  by_contra h
  have h1 : M0.det.natAbs = 1 := by have := Int.natAbs_pos.2 hdet; omega
  have hk := (kernel_iff M0 M0.adjugate M0.adjugate M0.det hdet (Matrix.adjugate_mul M0)
    (Matrix.mul_adjugate M0) (fun _ _ => rfl) (Pi.single ⟨0, hn⟩ 1)).1 (by
      show ∀ r, _
      intro r; rw [h1]; exact one_dvd _)
  obtain ⟨x, hx⟩ := hk
  have hmem : zVec (Pi.single ⟨0, hn⟩ (1:ℤ)) ∈ zLattice M0 := hx ▸ zVec_mulVec_mem M0 x
  have hne : zVec (Pi.single ⟨0, hn⟩ (1:ℤ)) ≠ 0 := by
    intro h0
    have := congrFun (zVec_eq_zero _ h0) ⟨0, hn⟩
    simp at this
  have hnorm : ‖zVec (Pi.single ⟨0, hn⟩ (1:ℤ))‖ = 1 := by
    rw [zVec_single, EuclideanSpace.norm_single]; simp
  have := lambda1_le_norm _ _ hmem hne
  linarith
theorem rpow_five_halves (n : ℕ) (hn : 0 < n) :
    (n:ℝ)^(3/2:ℝ) * (1 / (4 * (n:ℝ)^(5/2:ℝ))) = 1 / (4 * n) := by
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have : (n:ℝ)^(5/2:ℝ) = (n:ℝ)^(3/2:ℝ) * n := by
    rw [show (5/2:ℝ) = 3/2 + 1 by norm_num, Real.rpow_add hx, Real.rpow_one]
  rw [this]
  have : 0 < (n:ℝ)^(3/2:ℝ) := by positivity
  field_simp
theorem hstar_le_hmax (n hstar emax : ℕ) (Eb : ℝ) (hpow : 2 ^ hstar ≤ 4 * emax + 2)
    (hE : (emax : ℝ) ≤ Eb)
    (hEb : 4 * Eb + 2 ≤ (4:ℝ)^(n - n/16) / (2*((n - n/16 : ℕ):ℝ)+1)) : hstar ≤ hmax n := by
  apply Nat.le_log_of_pow_le (by norm_num)
  have hk := four_pow_le_prod n
  have h1 : (2:ℝ) ^ hstar ≤ 4 * (emax:ℝ) + 2 := by exact_mod_cast hpow
  have h3 : (4:ℝ)^(n - n/16) / (2*((n - n/16 : ℕ):ℝ)+1) ≤ ((moduli n).prod : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have : ((4 ^ (n - n / 16) : ℕ) : ℝ) ≤ (((2 * (n - n / 16) + 1) * (moduli n).prod : ℕ) : ℝ) := by
      exact_mod_cast hk
    rw [Nat.cast_pow, Nat.cast_mul] at this
    have e : (((2 * (n - n / 16) + 1 : ℕ)) : ℝ) = 2*((n - n/16 : ℕ):ℝ)+1 := by
      rw [Nat.cast_add, Nat.cast_mul]; norm_num
    rw [e, mul_comm] at this
    exact_mod_cast this
  have : (2:ℝ) ^ hstar ≤ ((moduli n).prod : ℝ) := by linarith
  exact_mod_cast this
theorem Eb_le_G1 (n : ℕ) (ν S ρ X : ℝ) (hν : 0 < ν) (hSρ : S * ρ ≤ X)
    (hup : X ≤ ν*(3/2 : ℝ)^n*(2 : ℝ)^(((n : ℝ)+1)/2)) :
    4 * ((1+1/ν)*S*ρ + 1/2 + 1/2*(3/2 : ℝ)^n) + 2 ≤
      4*(ν+1)*(3/2:ℝ)^n*(2:ℝ)^(((n:ℝ)+1)/2) + 2*(3/2:ℝ)^n + 4 := by
  have h0 : 0 ≤ 1 + 1/ν := by positivity
  have : (1+1/ν)*(S*ρ) ≤ (1+1/ν)*(ν*(3/2:ℝ)^n*(2:ℝ)^(((n:ℝ)+1)/2)) :=
    mul_le_mul_of_nonneg_left (le_trans hSρ hup) h0
  have e2 : (1+1/ν)*(ν*(3/2:ℝ)^n*(2:ℝ)^(((n:ℝ)+1)/2)) = (ν+1)*(3/2:ℝ)^n*(2:ℝ)^(((n:ℝ)+1)/2) := by
    field_simp
  have e1 : (1+1/ν)*S*ρ = (1+1/ν)*(S*ρ) := by ring
  rw [e1]; linarith
theorem Eb_le_thin (n : ℕ) (ν S ρ lam : ℝ) (hν : 0 < ν) (hS : 0 < S)
    (hρ : ρ ≤ lam / (4 * (n:ℝ)^(5/2:ℝ))) (hlow : ν*(3/2 : ℝ)^n ≤ S*lam) :
    (1+1/ν)*S*ρ + 1/2 + 1/2*(3/2 : ℝ)^n ≤ (1+1/ν)*(S*lam)/(4*(n:ℝ)^(5/2:ℝ)) + S*lam/ν := by
  have ha : (1+1/ν)*S*ρ ≤ (1+1/ν)*(S*lam)/(4*(n:ℝ)^(5/2:ℝ)) := by
    have : S * ρ ≤ S * (lam / (4 * (n:ℝ)^(5/2:ℝ))) := mul_le_mul_of_nonneg_left hρ hS.le
    have h0 : 0 ≤ 1 + 1/ν := by positivity
    have := mul_le_mul_of_nonneg_left this h0
    calc (1+1/ν)*S*ρ = (1+1/ν)*(S*ρ) := by ring
      _ ≤ (1+1/ν)*(S * (lam / (4 * (n:ℝ)^(5/2:ℝ)))) := this
      _ = _ := by ring
  have hb : 1/2 + 1/2*(3/2 : ℝ)^n ≤ S*lam/ν := by
    rw [le_div_iff₀ hν]
    have : (1:ℝ) ≤ (3/2:ℝ)^n := one_le_pow₀ (by norm_num)
    nlinarith
  linarith
theorem thin_chain (n : ℕ) (hn : 0 < n) (ν X Eb lamM pm : ℝ) (hν : 0 < ν) (hX : 0 < X)
    (hpm0 : 0 ≤ pm) (hpm : pm ≤ PP n) (hPP : (0:ℝ) < PP n)
    (hEb : Eb ≤ (1+1/ν)*X/(4*(n:ℝ)^(5/2:ℝ)) + X/ν)
    (hG2 : (PP n:ℝ)*((1+1/ν)/(2*n) + 2*(n:ℝ)^(3/2:ℝ)/ν) ≤ 1 - Real.sqrt n/ν)
    (hlam : (1 - Real.sqrt n/ν) * X ≤ lamM) (g : ℝ) (hg0 : 0 ≤ g) (hg : g < 4 * Eb) :
    (n:ℝ)^(3/2:ℝ) * pm * g/2 < lamM := by
  have hn32 : (0:ℝ) < (n:ℝ)^(3/2:ℝ) := by positivity
  have hr := rpow_five_halves n hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (n:ℝ)^(3/2:ℝ) * pm * g/2 ≤ (n:ℝ)^(3/2:ℝ) * PP n * g/2 := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpm hn32.le) hg0
    linarith
  have h2 : (n:ℝ)^(3/2:ℝ) * PP n * g/2 < (n:ℝ)^(3/2:ℝ) * PP n * (4*Eb)/2 := by
    have := mul_lt_mul_of_pos_left hg (mul_pos hn32 hPP)
    linarith
  have h3 : (n:ℝ)^(3/2:ℝ) * PP n * (4*Eb)/2 ≤
      X * ((PP n:ℝ)*((1+1/ν)/(2*n) + 2*(n:ℝ)^(3/2:ℝ)/ν)) := by
    calc (n:ℝ)^(3/2:ℝ) * PP n * (4 * Eb)/2 = 2 * ((n:ℝ)^(3/2:ℝ) * PP n) * Eb := by ring
      _ ≤ 2 * ((n:ℝ)^(3/2:ℝ) * PP n) * ((1+1/ν)*X/(4*(n:ℝ)^(5/2:ℝ)) + X/ν) :=
          mul_le_mul_of_nonneg_left hEb (by positivity)
      _ = X * (PP n:ℝ) * (2 * (1+1/ν) * ((n:ℝ)^(3/2:ℝ) * (1/(4*(n:ℝ)^(5/2:ℝ))))
          + 2*(n:ℝ)^(3/2:ℝ)/ν) := by ring
      _ = X * ((PP n:ℝ)*((1+1/ν)/(2*n) + 2*(n:ℝ)^(3/2:ℝ)/ν)) := by
          rw [hr]; field_simp; ring
  have h4 : X * ((PP n:ℝ)*((1+1/ν)/(2*n) + 2*(n:ℝ)^(3/2:ℝ)/ν)) ≤ X * (1 - Real.sqrt n/ν) :=
    mul_le_mul_of_nonneg_left hG2 hX.le
  have h5 : X * (1 - Real.sqrt n/ν) ≤ lamM := by rw [mul_comm]; exact hlam
  linarith
theorem emax_facts {n : ℕ} (hn : 0 < n) (e : Fin n → ℤ) :
    ∃ emax : ℕ, (∀ i, (e i).natAbs ≤ emax) ∧ (∃ i0, (e i0).natAbs = emax) := by
  classical
  refine ⟨Finset.univ.sup (fun i => (e i).natAbs), fun i => Finset.le_sup (f := fun i => (e i).natAbs)
    (Finset.mem_univ i), ?_⟩
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup _ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => (e i).natAbs)
  exact ⟨i0, hi0.symm⟩
theorem size_facts (emax : ℕ) :
    emax < 2 ^ (Nat.size emax + 1 - 1) ∧ 2 ^ (Nat.size emax + 1) ≤ 4 * emax + 2 ∧
      (1 ≤ emax → 2 ^ (Nat.size emax + 1) - 1 < 4 * emax) := by
  refine ⟨by rw [Nat.add_sub_cancel]; exact Nat.lt_size_self _, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos emax with h0 | h0
    · rw [h0]; simp
    · have : 2 ^ (Nat.size emax - 1) ≤ emax := Nat.lt_size.1 (by
        have := Nat.size_pos.2 h0; omega)
      have hs : Nat.size emax = Nat.size emax - 1 + 1 := by have := Nat.size_pos.2 h0; omega
      rw [hs, pow_succ, pow_succ]
      omega
  · intro h0
    have : 2 ^ (Nat.size emax - 1) ≤ emax := Nat.lt_size.1 (by
        have := Nat.size_pos.2 h0; omega)
    have hs : Nat.size emax = Nat.size emax - 1 + 1 := by have := Nat.size_pos.2 h0; omega
    have : 2 ^ (Nat.size emax + 1) ≤ 4 * emax := by rw [hs, pow_succ, pow_succ]; omega
    omega
theorem inbox_of_emax {n : ℕ} (e : Fin n → ℤ) (emax h : ℕ) (hle : ∀ i, (e i).natAbs ≤ emax)
    (hlt : emax < 2 ^ (h - 1)) : InBox h e := by
  intro r
  have h1 := hle r
  have : (e r).natAbs < 2 ^ (h - 1) := lt_of_le_of_lt h1 hlt
  have h2 : ((e r).natAbs : ℤ) < 2 ^ (h - 1) := by exact_mod_cast this
  rw [Int.natCast_natAbs] at h2
  have := abs_lt.1 h2
  constructor <;> linarith [this.1, this.2]
end ChvatalOneHard398.SAT.Dec
namespace ChvatalOneHard398.SAT.Dec
open ChvatalOneHard398.SAT
open scoped BigOperators
theorem large_facts (x : BDDInput) (hP : BDDPromise x) (hG : Good x.n)
    (B' : Matrix (Fin x.n) (Fin x.n) ℚ) (v0 : Fin x.n → ℚ) (S : ℚ)
    (M0 : Matrix (Fin x.n) (Fin x.n) ℤ) (t' : Fin x.n → ℤ)
    (hL : qLattice B' = qLattice x.basis) (hv0 : qVec v0 ∈ qLattice x.basis) (hS : 0 < S)
    (hM0det : M0.det ≠ 0)
    (hlow : ((nu x.n : ℚ) : ℝ)*(3/2 : ℝ)^x.n ≤ (S : ℝ)*RegevLWE.SmoothingLB.lambda1 (qLattice x.basis))
    (hup : (S : ℝ)*RegevLWE.SmoothingLB.lambda1 (qLattice x.basis) ≤
      ((nu x.n : ℚ) : ℝ)*(3/2 : ℝ)^x.n*(2 : ℝ)^(((x.n : ℝ)+1)/2))
    (hlam : (1-Real.sqrt x.n/((nu x.n : ℚ) : ℝ))*(S : ℝ)*RegevLWE.SmoothingLB.lambda1 (qLattice x.basis) ≤
      RegevLWE.SmoothingLB.lambda1 (zLattice M0))
    (herr : ∀ (vstar : E x.n) (ystar : Fin x.n → ℤ),
      vstar ∈ qLattice x.basis →
      ‖qVec x.target-vstar‖ = latticeDist (qLattice x.basis) (qVec x.target) →
      vstar = qVec v0 + WithLp.toLp 2 (fun i => ∑ j, (B' i j : ℝ)*(ystar j : ℝ)) →
      ∀ i, |((t' i - ∑ j, M0 i j * ystar j : ℤ) : ℝ)| ≤
        (1+1/((nu x.n : ℚ) : ℝ))*(S : ℝ)*latticeDist (qLattice x.basis) (qVec x.target) +
        1/2 + 1/2*(3/2 : ℝ)^x.n) :
    ∃ (ystar : Fin x.n → ℤ) (hstar : ℕ), 1 ≤ hstar ∧ hstar ≤ hmax x.n ∧
      (∀ h ≤ hstar, (x.n:ℝ)^(3/2:ℝ) * ((moduli x.n).foldl max 0 : ℕ) * ((2:ℝ)^h - 1)/2 <
        RegevLWE.SmoothingLB.lambda1 (zLattice M0)) ∧
      InBox hstar (t' - M0.mulVec ystar) ∧ 2 ≤ M0.det.natAbs ∧
      BDDCorrect x (outVec B' v0 ystar) ∧
      (∀ r, |(t' - M0.mulVec ystar) r| < 2 ^ hmax x.n) := by
  obtain ⟨hn0, hdet, hprom⟩ := hP
  obtain ⟨hG0, hG1, hG2, hG3, hG4, hG5⟩ := hG
  rw [nu_cast] at hlow hup hlam herr
  have hνpos : 0 < nuR x.n := nu_pos x.n
  have hSR : (0:ℝ) < S := by exact_mod_cast hS
  have hX : 0 < (S:ℝ) * RegevLWE.SmoothingLB.lambda1 (qLattice x.basis) :=
    lt_of_lt_of_le (by positivity) hlow
  obtain ⟨vs, hvsL, hvs⟩ := exists_closest x.basis hdet (qVec x.target)
  have hdiff : vs - qVec v0 ∈ qLattice B' := by rw [hL]; exact Submodule.sub_mem _ hvsL hv0
  obtain ⟨ystar, hy⟩ := coeffs_of_mem B' _ hdiff
  have hvs_eq : vs = qVec v0 + WithLp.toLp 2 (fun i => ∑ j, (B' i j : ℝ) * (ystar j : ℝ)) := by
    rw [← hy]; abel
  have hρ' : ‖qVec x.target - vs‖ = latticeDist (qLattice x.basis) (qVec x.target) := by
    rw [norm_sub_rev]; exact hvs
  have hρ0 : 0 ≤ latticeDist (qLattice x.basis) (qVec x.target) := by
    rw [← hvs]; exact norm_nonneg _
  have herr' := herr vs ystar hvsL hρ' hvs_eq
  have he_i : ∀ i, (t' - M0.mulVec ystar) i = t' i - ∑ j, M0 i j * ystar j := by
    intro i; simp [Matrix.mulVec, dotProduct]
  obtain ⟨emax, hle, i0, hi0⟩ := emax_facts hn0 (t' - M0.mulVec ystar)
  have hemaxR : (emax : ℝ) ≤ (1+1/nuR x.n)*(S:ℝ)*latticeDist (qLattice x.basis) (qVec x.target) +
      1/2 + 1/2*(3/2 : ℝ)^x.n := by
    have h1 := herr' i0
    rw [← he_i i0] at h1
    have : ((emax : ℕ) : ℝ) = |(((t' - M0.mulVec ystar) i0 : ℤ) : ℝ)| := by
      rw [← hi0, Nat.cast_natAbs, Int.cast_abs]
    rw [this]; exact h1
  obtain ⟨hsz1, hsz2, hsz3⟩ := size_facts emax
  have hbox := inbox_of_emax _ emax (Nat.size emax + 1) hle hsz1
  have hbdd : latticeDist (qLattice x.basis) (qVec x.target) ≤
      RegevLWE.SmoothingLB.lambda1 (qLattice x.basis) / (4 * (x.n:ℝ)^(5/2:ℝ)) := by
    have := hprom; unfold bddFactor at this; rw [div_mul_eq_mul_div, one_mul] at this; exact this
  have hn52 : (1:ℝ) ≤ 4 * (x.n:ℝ)^(5/2:ℝ) := by
    have hx1 : (1:ℝ) ≤ x.n := by exact_mod_cast hn0
    have : (1:ℝ) ≤ (x.n:ℝ)^(5/2:ℝ) := Real.one_le_rpow hx1 (by norm_num)
    linarith
  have hlam0 : 0 ≤ RegevLWE.SmoothingLB.lambda1 (qLattice x.basis) := by
    by_contra hc; push_neg at hc; nlinarith
  have hSρ1 : (S:ℝ) * latticeDist (qLattice x.basis) (qVec x.target) ≤
      (S:ℝ) * RegevLWE.SmoothingLB.lambda1 (qLattice x.basis) := by
    apply mul_le_mul_of_nonneg_left _ hSR.le
    refine le_trans hbdd ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hstar_le : Nat.size emax + 1 ≤ hmax x.n := by
    apply hstar_le_hmax x.n _ emax _ hsz2 hemaxR
    exact le_trans (Eb_le_G1 x.n _ _ _ _ hνpos hSρ1 hup) hG1
  have hlam1 : (1 - Real.sqrt x.n/nuR x.n) * (nuR x.n*(3/2:ℝ)^x.n) ≤
      RegevLWE.SmoothingLB.lambda1 (zLattice M0) := by
    refine le_trans ?_ hlam
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlow hG5.le
  have hlam2 : (1 - Real.sqrt x.n/nuR x.n) * ((S:ℝ) * RegevLWE.SmoothingLB.lambda1 (qLattice x.basis)) ≤
      RegevLWE.SmoothingLB.lambda1 (zLattice M0) := by
    rw [← mul_assoc]; exact hlam
  have hpmax : (((moduli x.n).foldl max 0 : ℕ) : ℝ) ≤ PP x.n := by exact_mod_cast pmax_le x.n
  have hPP : (0:ℝ) < PP x.n := by
    have : 0 < PP x.n := by unfold PP; omega
    exact_mod_cast this
  have hD : 2 ≤ M0.det.natAbs := det_ge_two hn0 M0 hM0det (lt_of_lt_of_le hG4 hlam1)
  have hEb2 := Eb_le_thin x.n _ _ _ _ hνpos hSR hbdd hlow
  refine ⟨ystar, Nat.size emax + 1, by omega, hstar_le, ?_, hbox, hD, ?_, ?_⟩
  · intro h hh
    have hph0 : (0:ℝ) ≤ (2:ℝ)^h - 1 := by
      have : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
      linarith
    rcases Nat.eq_zero_or_pos emax with h0 | h0
    · have hh1 : h ≤ 1 := by rw [h0] at hh; simpa using hh
      have hph : (2:ℝ)^h - 1 ≤ 1 := by
        have : (2:ℝ)^h ≤ 2^1 := pow_le_pow_right₀ (by norm_num) hh1
        linarith
      have hn32 : (0:ℝ) ≤ (x.n:ℝ)^(3/2:ℝ) := by positivity
      have : (x.n:ℝ)^(3/2:ℝ) * ((moduli x.n).foldl max 0 : ℕ) * ((2:ℝ)^h - 1)/2 ≤
          (x.n:ℝ)^(3/2:ℝ) * PP x.n / 2 := by
        have := mul_le_mul (mul_le_mul_of_nonneg_left hpmax hn32) hph hph0 (by positivity)
        linarith
      linarith [lt_of_lt_of_le hG3 hlam1]
    · have hlt4 := hsz3 h0
      have hg : (2:ℝ)^h - 1 < 4 * ((1+1/nuR x.n)*(S:ℝ)*latticeDist (qLattice x.basis) (qVec x.target) +
          1/2 + 1/2*(3/2 : ℝ)^x.n) := by
        have h2 : (2:ℝ)^h ≤ 2^(Nat.size emax + 1) := pow_le_pow_right₀ (by norm_num) hh
        have h3 : ((2 ^ (Nat.size emax + 1) - 1 : ℕ) : ℝ) < ((4 * emax : ℕ) : ℝ) := by
          exact_mod_cast hlt4
        have h2p : 1 ≤ 2 ^ (Nat.size emax + 1) := Nat.one_le_two_pow
        rw [Nat.cast_sub h2p, Nat.cast_pow, Nat.cast_mul] at h3
        norm_num at h3
        linarith
      exact thin_chain x.n hn0 _ _ _ _ _ hνpos hX (by positivity) hpmax hPP hEb2 hG2 hlam2 _ hph0 hg
  · refine ⟨fun r => v0 r + ∑ j, B' r j * (ystar j : ℚ), rfl, ?_, ?_⟩
    · exact outVec_mem x.basis B' v0 hL hv0 ystar
    · rw [qVec_add_mul, ← hvs_eq]; exact hvs
  · intro r
    have h2 : emax < 2 ^ hmax x.n := lt_of_lt_of_le (by simpa using hsz1)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have : (((t' - M0.mulVec ystar) r).natAbs) < 2 ^ hmax x.n := lt_of_le_of_lt (hle r) h2
    have : ((((t' - M0.mulVec ystar) r).natAbs : ℕ) : ℤ) < 2 ^ hmax x.n := by exact_mod_cast this
    rw [Int.natCast_natAbs] at this
    exact this
end ChvatalOneHard398.SAT.Dec
namespace ChvatalOneHard398.SAT.Dec
open ChvatalOneHard398.SAT OnlineCRS.Combine
open scoped BigOperators
theorem encodePosNum_lt (p : PosNum) : (p : ℕ) < 2 ^ (Computability.encodePosNum p).length := by
  induction p with
  | one => simp [Computability.encodePosNum]
  | bit0 p ih =>
    simp only [Computability.encodePosNum, List.length_cons, PosNum.cast_bit0, pow_succ]
    omega
  | bit1 p ih =>
    simp only [Computability.encodePosNum, List.length_cons, PosNum.cast_bit1, pow_succ]
    omega
theorem encodeNat_lt (k : ℕ) : k < 2 ^ (Computability.encodeNat k).length := by
  unfold Computability.encodeNat
  have h := Num.to_of_nat k
  generalize (k : Num) = m at h
  subst h
  cases m with
  | zero => simp [Computability.encodeNum]
  | pos p => simpa [Computability.encodeNum] using encodePosNum_lt p
theorem encNat_lt (k : ℕ) : k < 2 ^ (encNat k).length := by
  unfold encNat; rw [List.length_map]; exact encodeNat_lt k
theorem natAbs_lt_encRat (z : ℤ) : z.natAbs < 2 ^ (encRat (z : ℚ)).length := by
  have h := encNat_lt z.natAbs
  refine lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) ?_)
  unfold encRat encInt
  simp
  omega
theorem length_le_flatMap {α β : Type} (l : List α) (f : α → List β) {x : α} (hx : x ∈ l) :
    (f x).length ≤ (l.flatMap f).length := by
  rw [List.length_flatMap]
  exact List.le_sum_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩)
theorem encVec_entry {k : ℕ} (v : Fin k → ℚ) (j : Fin k) :
    (encRat (v j)).length ≤ (encVec v).length := by
  unfold encVec
  refine le_trans ?_ (length_le_flatMap _ (fun j => encRat (v j) ++ [3]) (List.mem_finRange j))
  simp
theorem encVec_len {k : ℕ} (v : Fin k → ℚ) : k ≤ (encVec v).length := by
  unfold encVec
  rw [List.length_flatMap]
  have : ∀ a ∈ List.finRange k, 1 ≤ (encRat (v a) ++ [3]).length := fun a _ => by simp
  calc k = ((List.finRange k).map (fun _ => 1)).sum := by simp
    _ ≤ _ := List.sum_le_sum (by
        intro a ha
        simp [List.mem_map] at ha
        simp)
theorem encMat_entry {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℚ) (i : Fin p) (j : Fin q) :
    (encRat (A i j)).length ≤ (RobustToDynamics.encMat A).length := by
  unfold RobustToDynamics.encMat
  refine le_trans (encVec_entry (A i) j) ?_
  refine le_trans ?_ (length_le_flatMap _ (fun i => encVec (A i) ++ [3]) (List.mem_finRange i))
  simp
theorem frame_len (w : List Sym) : w.length ≤ (frame w).length := by
  unfold frame; simp; omega
theorem matrix_entry_lt (o : RoundData) (i j : Fin o.n) :
    (o.matrix i j).natAbs < 2 ^ (encRoundData o).length := by
  refine lt_of_lt_of_le (natAbs_lt_encRat _) (Nat.pow_le_pow_right (by norm_num) ?_)
  have h1 := encMat_entry (fun i j => (o.matrix i j : ℚ)) i j
  have h2 := frame_len (RobustToDynamics.encMat (fun i j => (o.matrix i j : ℚ)))
  unfold encRoundData
  simp only [List.length_append]
  omega
theorem target_entry_lt (o : RoundData) (i : Fin o.n) :
    (o.target i).natAbs < 2 ^ (encRoundData o).length := by
  refine lt_of_lt_of_le (natAbs_lt_encRat _) (Nat.pow_le_pow_right (by norm_num) ?_)
  have h1 := encVec_entry (fun i => (o.target i : ℚ)) i
  unfold encRoundData
  simp only [List.length_append]
  omega
theorem n_le_enc (o : RoundData) : o.n ≤ (encRoundData o).length := by
  have h1 := encVec_len (fun i => (o.target i : ℚ))
  unfold encRoundData
  simp only [List.length_append]
  omega
theorem adj_bound {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (A : ℕ) (hA1 : 1 ≤ A)
    (hA : ∀ i j, |M0 i j| ≤ A) (r j : Fin n) :
    |M0.adjugate r j| ≤ (n.factorial * A ^ n : ℕ) := by
  rw [Matrix.adjugate_apply]
  have hb : ∀ a b, (AbsoluteValue.abs : AbsoluteValue ℤ ℤ) ((M0.updateRow j (Pi.single r 1)) a b) ≤ (A:ℤ) := by
    intro a b
    simp only [AbsoluteValue.abs_apply]
    by_cases ha : a = j
    · subst ha
      simp only [Matrix.updateRow_self]
      by_cases hb : b = r
      · subst hb; simp; exact_mod_cast hA1
      · simp [Pi.single_apply, hb]
    · rw [Matrix.updateRow_ne ha]; exact hA a b
  have := Matrix.det_le hb
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast
  exact this
theorem ystar_bound {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (hdet : M0.det ≠ 0) (t' y : Fin n → ℤ)
    (A T Hm : ℕ) (hA1 : 1 ≤ A) (hA : ∀ i j, |M0 i j| ≤ A) (hT : ∀ i, |t' i| ≤ T)
    (he : ∀ r, |(t' - M0.mulVec y) r| < 2 ^ Hm) (r : Fin n) :
    |y r| ≤ (n * (n.factorial * A ^ n) * (T + 2 ^ Hm) : ℕ) := by
  have h1 : M0.adjugate.mulVec (M0.mulVec y) = M0.det • y := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    ext s; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hMy : M0.mulVec y = t' - (t' - M0.mulVec y) := by abel
  have hr := congrFun h1 r
  simp only [Pi.smul_apply, smul_eq_mul] at hr
  have hdet1 : 1 ≤ |M0.det| := Int.one_le_abs hdet
  have hyr : |y r| ≤ |M0.det * y r| := by
    rw [abs_mul]; nlinarith [abs_nonneg (y r)]
  rw [← hr] at hyr
  refine le_trans hyr ?_
  unfold Matrix.mulVec dotProduct
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ j, |M0.adjugate r j * (M0.mulVec y) j| ≤
      ((n.factorial * A ^ n : ℕ) : ℤ) * ((T + 2 ^ Hm : ℕ) : ℤ) := by
    intro j
    rw [abs_mul]
    apply mul_le_mul (adj_bound M0 A hA1 hA r j) _ (abs_nonneg _) (by positivity)
    rw [hMy]
    simp only [Pi.sub_apply]
    have := he j
    have h2 := hT j
    calc |t' j - (t' - M0.mulVec y) j| ≤ |t' j| + |(t' - M0.mulVec y) j| := abs_sub _ _
      _ ≤ (T:ℤ) + 2 ^ Hm := by linarith
      _ = ((T + 2 ^ Hm : ℕ) : ℤ) := by push_cast; ring
  calc ∑ j, |M0.adjugate r j * (M0.mulVec y) j| ≤ ∑ _j : Fin n, ((n.factorial * A ^ n : ℕ) : ℤ) *
        ((T + 2 ^ Hm : ℕ) : ℤ) := Finset.sum_le_sum (fun j _ => hterm j)
    _ = _ := by simp; ring
theorem final_numeric (n Lo hm : ℕ) (hn : n ≤ Lo) (hh : hm ≤ 2 * Lo * (2 * Lo + 1)) :
    n * (n.factorial * (2 ^ Lo) ^ n) * (2 ^ Lo + 2 ^ hm) < 2 ^ (8 * (Lo + 1) ^ 3) := by
  have h1 : n ≤ 2 ^ Lo := le_trans hn (Nat.lt_two_pow_self).le
  have h2 : n.factorial ≤ 2 ^ (Lo * Lo) := by
    calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (2 ^ Lo) ^ n := Nat.pow_le_pow_left h1 n
      _ ≤ (2 ^ Lo) ^ Lo := Nat.pow_le_pow_right (Nat.one_le_two_pow) hn
      _ = 2 ^ (Lo * Lo) := by rw [← pow_mul]
  have h3 : (2 ^ Lo) ^ n ≤ 2 ^ (Lo * Lo) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hn)
  have h4 : 2 ^ Lo + 2 ^ hm ≤ 2 ^ (2 * Lo * (2 * Lo + 1) + 1) := by
    have a : 2 ^ Lo ≤ 2 ^ (2 * Lo * (2 * Lo + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have b : 2 ^ hm ≤ 2 ^ (2 * Lo * (2 * Lo + 1)) := Nat.pow_le_pow_right (by norm_num) hh
    rw [pow_succ]; omega
  calc n * (n.factorial * (2 ^ Lo) ^ n) * (2 ^ Lo + 2 ^ hm)
      ≤ 2 ^ Lo * (2 ^ (Lo * Lo) * 2 ^ (Lo * Lo)) * 2 ^ (2 * Lo * (2 * Lo + 1) + 1) := by
        apply Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)) h4
    _ = 2 ^ (Lo + (Lo * Lo + Lo * Lo) + (2 * Lo * (2 * Lo + 1) + 1)) := by
        rw [← pow_add, ← pow_add, ← pow_add]
    _ < 2 ^ (8 * (Lo + 1) ^ 3) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
theorem hmax_le_enc (n Lo : ℕ) (hn : n ≤ Lo) : hmax n ≤ 2 * Lo * (2 * Lo + 1) := by
  have h := hmax_le n
  have h2 := PP_le n
  calc hmax n ≤ PP n * (PP n + 1) := h
    _ ≤ (2 * Lo) * (2 * Lo + 1) := Nat.mul_le_mul (by omega) (by omega)
theorem ystar_range (o : RoundData) (M0 : Matrix (Fin o.n) (Fin o.n) ℤ) (hM : M0 = o.matrix)
    (t' : Fin o.n → ℤ) (ht : t' = o.target) (hdet : M0.det ≠ 0) (y : Fin o.n → ℤ)
    (he : ∀ r, |(t' - M0.mulVec y) r| < 2 ^ hmax o.n) (r : Fin o.n) :
    0 ≤ y r + 2 ^ bitsB o ∧ y r + 2 ^ bitsB o < 2 ^ (bitsB o + 1) := by
  set Lo := (encRoundData o).length
  have hA : ∀ i j, |M0 i j| ≤ ((2 ^ Lo : ℕ) : ℤ) := by
    intro i j; subst hM
    have := matrix_entry_lt o i j
    rw [← Int.natCast_natAbs]; exact_mod_cast this.le
  have hT : ∀ i, |t' i| ≤ ((2 ^ Lo : ℕ) : ℤ) := by
    intro i; subst ht
    have := target_entry_lt o i
    rw [← Int.natCast_natAbs]; exact_mod_cast this.le
  have hb := ystar_bound M0 hdet t' y (2 ^ Lo) (2 ^ Lo) (hmax o.n) Nat.one_le_two_pow hA hT he r
  have hnum := final_numeric o.n Lo (hmax o.n) (n_le_enc o) (hmax_le_enc o.n Lo (n_le_enc o))
  have hlt : |y r| < 2 ^ bitsB o := by
    have : ((o.n * (o.n.factorial * (2 ^ Lo) ^ o.n) * (2 ^ Lo + 2 ^ hmax o.n) : ℕ) : ℤ) <
        ((2 ^ (8 * (Lo + 1) ^ 3) : ℕ) : ℤ) := by exact_mod_cast hnum
    unfold bitsB
    push_cast at this hb ⊢
    linarith
  have := abs_lt.1 hlt
  constructor
  · linarith
  · rw [pow_succ]; linarith
end ChvatalOneHard398.SAT.Dec
namespace ChvatalOneHard398.SAT.Dec
open ChvatalOneHard398.SAT
open scoped BigOperators
theorem foldl_pick {β : Type} (l : List (β × ℚ)) : ∀ a : β × ℚ, ∃ b, l.foldl pickMin (some a) = some b ∧
    (b = a ∨ b ∈ l) ∧ b.2 ≤ a.2 ∧ ∀ c ∈ l, b.2 ≤ c.2 := by
  induction l with
  | nil => intro a; exact ⟨a, rfl, Or.inl rfl, le_rfl, by simp⟩
  | cons c l ih =>
    intro a
    have hp : pickMin (some a) c = some (if c.2 < a.2 then c else a) := by
      simp only [pickMin]; split_ifs <;> rfl
    obtain ⟨b, hb, hmem, hle, hall⟩ := ih (if c.2 < a.2 then c else a)
    refine ⟨b, by simpa [List.foldl_cons, hp] using hb, ?_, ?_, ?_⟩
    · rcases hmem with h | h
      · by_cases hc : c.2 < a.2
        · rw [if_pos hc] at h; exact Or.inr (by simp [h])
        · rw [if_neg hc] at h; exact Or.inl h
      · exact Or.inr (by simp [h])
    · by_cases hc : c.2 < a.2
      · rw [if_pos hc] at hle; linarith
      · rw [if_neg hc] at hle; exact hle
    · intro c' hc'
      simp only [List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · by_cases hc : c'.2 < a.2
        · rw [if_pos hc] at hle; exact hle
        · rw [if_neg hc] at hle; push_neg at hc; linarith
      · exact hall c' hc'
theorem foldl_pick_none {β : Type} (l : List (β × ℚ)) (hl : l ≠ []) :
    ∃ b, l.foldl pickMin none = some b ∧ b ∈ l ∧ ∀ c ∈ l, b.2 ≤ c.2 := by
  obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨b, hb, hmem, hle, hall⟩ := foldl_pick l' c
  refine ⟨b, by simpa [List.foldl_cons, pickMin] using hb, ?_, ?_⟩
  · rcases hmem with h | h
    · simp [h]
    · simp [h]
  · intro c' hc'
    simp only [List.mem_cons] at hc'
    rcases hc' with rfl | hc'
    · exact hle
    · exact hall c' hc'
theorem mem_boxList (E : ℕ) : ∀ n (v : Fin n → ℤ), (∀ i, |v i| ≤ E) → List.ofFn v ∈ boxList n E := by
  intro n
  induction n with
  | zero => intro v _; simp [boxList]
  | succ n ih =>
    intro v hv
    rw [List.ofFn_succ]
    unfold boxList
    rw [List.mem_flatMap]
    refine ⟨(v 0 + E).toNat, ?_, ?_⟩
    · have := abs_le.1 (hv 0)
      rw [List.mem_range]
      omega
    · rw [List.mem_map]
      refine ⟨List.ofFn (fun i => v i.succ), ih _ (fun i => hv i.succ), ?_⟩
      have := abs_le.1 (hv 0)
      congr 1
      omega
theorem getD_ofFn {n : ℕ} (v : Fin n → ℤ) (r : Fin n) : (List.ofFn v).getD r.1 0 = v r := by
  rw [List.getD_eq_getElem _ _ (by simp)]; simp
theorem candOf_star {n : ℕ} (B' : Matrix (Fin n) (Fin n) ℚ) (v0 : Fin n → ℚ)
    (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (t : Fin n → ℚ) (hdet : M0.det ≠ 0)
    (y : Fin n → ℤ) :
    candOf B' v0 M0 t' t (List.ofFn (t' - M0.mulVec y)) =
      some (y, ∑ r, (v0 r + ∑ j, B' r j * (y j : ℚ) - t r) ^ 2) := by
  have hw : Matrix.mulVec M0.adjugate (fun r => t' r - (List.ofFn (t' - M0.mulVec y)).getD r.1 0) =
      M0.det • y := by
    have : (fun r : Fin n => t' r - (List.ofFn (t' - M0.mulVec y)).getD r.1 0) = M0.mulVec y := by
      funext r; rw [getD_ofFn]; simp
    rw [this, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    ext s; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  unfold candOf
  simp only [hw]
  have hdv : ∀ r, M0.det ∣ (M0.det • y) r := fun r => by simp
  rw [if_pos hdv]
  have hy' : ∀ r, (M0.det • y) r / M0.det = y r := by
    intro r; simp [Int.mul_ediv_cancel_left _ hdet]
  simp only [hy']
theorem candOf_spec {n : ℕ} (B' : Matrix (Fin n) (Fin n) ℚ) (v0 : Fin n → ℚ)
    (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (t : Fin n → ℚ) (e : List ℤ)
    (b : (Fin n → ℤ) × ℚ) (hb : candOf B' v0 M0 t' t e = some b) :
    b.2 = ∑ r, (v0 r + ∑ j, B' r j * (b.1 j : ℚ) - t r) ^ 2 := by
  unfold candOf at hb
  dsimp only at hb
  split_ifs at hb
  simp only [Option.some.injEq] at hb
  rw [← hb]
theorem norm_sq_eq {n : ℕ} (w t : Fin n → ℚ) :
    ‖qVec w - qVec t‖ ^ 2 = ((∑ r, (w r - t r) ^ 2 : ℚ) : ℝ) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  push_cast
  apply Finset.sum_congr rfl
  intro r _
  simp [qVec, Real.norm_eq_abs, sq_abs]
theorem dist_le_of_mem {n : ℕ} (L : Submodule ℤ (E n)) (t v : E n) (hv : v ∈ L) :
    latticeDist L t ≤ ‖v - t‖ := by
  apply csInf_le
  · exact ⟨0, by rintro r ⟨w, _, rfl⟩; exact norm_nonneg _⟩
  · exact ⟨v, hv, rfl⟩
theorem smallOut_correct (x : BDDInput) (B' : Matrix (Fin x.n) (Fin x.n) ℚ) (v0 : Fin x.n → ℚ)
    (M0 : Matrix (Fin x.n) (Fin x.n) ℤ) (t' : Fin x.n → ℤ) (hdetB : x.basis.det ≠ 0)
    (hL : qLattice B' = qLattice x.basis) (hv0 : qVec v0 ∈ qLattice x.basis)
    (hM0det : M0.det ≠ 0)
    (hE : ∀ (vstar : E x.n) (ystar : Fin x.n → ℤ),
      vstar ∈ qLattice x.basis →
      ‖qVec x.target-vstar‖ = latticeDist (qLattice x.basis) (qVec x.target) →
      vstar = qVec v0 + WithLp.toLp 2 (fun i => ∑ j, (B' i j : ℝ)*(ystar j : ℝ)) →
      ∀ i, |t' i - ∑ j, M0 i j * ystar j| ≤ (Ebox x.n : ℤ)) :
    BDDCorrect x (smallOut B' v0 M0 t' x.target) := by
  obtain ⟨vs, hvsL, hvs⟩ := exists_closest x.basis hdetB (qVec x.target)
  have hdiff : vs - qVec v0 ∈ qLattice B' := by rw [hL]; exact Submodule.sub_mem _ hvsL hv0
  obtain ⟨ystar, hy⟩ := coeffs_of_mem B' _ hdiff
  have hvs_eq : vs = qVec v0 + WithLp.toLp 2 (fun i => ∑ j, (B' i j : ℝ) * (ystar j : ℝ)) := by
    rw [← hy]; abel
  have hρ' : ‖qVec x.target - vs‖ = latticeDist (qLattice x.basis) (qVec x.target) := by
    rw [norm_sub_rev]; exact hvs
  have hb := hE vs ystar hvsL hρ' hvs_eq
  have hbox : ∀ i, |(t' - M0.mulVec ystar) i| ≤ (Ebox x.n : ℤ) := by
    intro i; have := hb i; simpa [Matrix.mulVec, dotProduct] using this
  set cands := (boxList x.n (Ebox x.n)).filterMap (candOf B' v0 M0 t' x.target) with hcands
  have hstar_mem : (ystar, ∑ r, (v0 r + ∑ j, B' r j * (ystar j : ℚ) - x.target r) ^ 2) ∈ cands := by
    rw [hcands, List.mem_filterMap]
    exact ⟨_, mem_boxList _ _ _ hbox, candOf_star B' v0 M0 t' x.target hM0det ystar⟩
  obtain ⟨b, hres, hbmem, hbmin⟩ := foldl_pick_none cands (List.ne_nil_of_mem hstar_mem)
  have hout : smallOut B' v0 M0 t' x.target = outVec B' v0 b.1 := by
    unfold smallOut; rw [← hcands, hres]
  rw [hout]
  refine ⟨fun r => v0 r + ∑ j, B' r j * (b.1 j : ℚ), rfl, outVec_mem x.basis B' v0 hL hv0 b.1, ?_⟩
  have hbmem' := hbmem
  rw [hcands, List.mem_filterMap] at hbmem'
  obtain ⟨e, _, hce⟩ := hbmem'
  have hb2 := candOf_spec B' v0 M0 t' x.target e b hce
  have hle := hbmin _ hstar_mem
  rw [hb2] at hle
  set w : Fin x.n → ℚ := fun r => v0 r + ∑ j, B' r j * (b.1 j : ℚ)
  set ws : Fin x.n → ℚ := fun r => v0 r + ∑ j, B' r j * (ystar j : ℚ)
  have hws : qVec ws = vs := by rw [qVec_add_mul, ← hvs_eq]
  have h1 : ‖qVec w - qVec x.target‖ ^ 2 ≤ ‖qVec ws - qVec x.target‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]; exact_mod_cast hle
  rw [hws, hvs] at h1
  have h2 := dist_le_of_mem _ (qVec x.target) _ (outVec_mem x.basis B' v0 hL hv0 b.1)
  have h0 : 0 ≤ latticeDist (qLattice x.basis) (qVec x.target) := by
    rw [← hvs]; exact norm_nonneg _
  have h3 : ‖qVec w - qVec x.target‖ ≤ latticeDist (qLattice x.basis) (qVec x.target) :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) h0 (by norm_num)).1 h1
  exact le_antisymm h3 h2
end ChvatalOneHard398.SAT.Dec
namespace ChvatalOneHard398.SAT.Dec
open ChvatalOneHard398.SAT OnlineCRS.Combine
open scoped BigOperators
def potential (n H B : ℕ) (hist : List Bool) : ℕ :=
  if hist.findIdx id = hist.length then (H - hist.length) + 1 + n * (B + 1)
  else n * (B + 1) - (hist.drop (hist.findIdx id + 1)).length
theorem core_potential {n : ℕ} (B' : Matrix (Fin n) (Fin n) ℚ) (v0 : Fin n → ℚ)
    (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (H B : ℕ) (hist : List Bool) (q : Formula)
    (h : coreLarge B' v0 M0 t' H B hist = .inl q) (b : Bool) :
    potential n H B (hist ++ [b]) < potential n H B hist := by
  unfold coreLarge at h
  have hle : hist.findIdx id ≤ hist.length := List.findIdx_le_length
  split_ifs at h with h1 h2 h3 h4 h5
  · 
    unfold potential
    rw [if_pos h2]
    cases b with
    | false =>
      have hf : (hist ++ [false]).findIdx id = (hist ++ [false]).length := by
        rw [List.findIdx_append, if_neg (by omega)]; simp; omega
      rw [if_pos hf]; simp; omega
    | true =>
      have hf : (hist ++ [true]).findIdx id = hist.length := by
        rw [List.findIdx_append, if_neg (by omega)]; simp
      rw [if_neg (by rw [hf]; simp), hf]
      simp
  · 
    unfold potential
    have hlt : hist.findIdx id < hist.length := lt_of_le_of_ne hle h2
    have hf : (hist ++ [b]).findIdx id = hist.findIdx id := by
      rw [List.findIdx_append, if_pos hlt]
    rw [if_neg h2, if_neg (by rw [hf]; simp; omega), hf]
    rw [List.drop_append_of_le_length (by omega)]
    simp only [List.length_append, List.length_singleton]
    omega
theorem encodePosNum_len (p : PosNum) : (Computability.encodePosNum p).length ≤ (p : ℕ) := by
  induction p with
  | one => simp [Computability.encodePosNum]
  | bit0 p ih =>
    simp only [Computability.encodePosNum, List.length_cons, PosNum.cast_bit0]
    have := PosNum.cast_pos (α := ℕ) p
    omega
  | bit1 p ih =>
    simp only [Computability.encodePosNum, List.length_cons, PosNum.cast_bit1]
    omega
theorem encNat_len_le (k : ℕ) : (encNat k).length ≤ k := by
  unfold encNat Computability.encodeNat
  rw [List.length_map]
  have h := Num.to_of_nat k
  generalize (k : Num) = m at h
  subst h
  cases m with
  | zero => simp [Computability.encodeNum]
  | pos p => simpa [Computability.encodeNum] using encodePosNum_len p
theorem n_le_encBDD (x : BDDInput) : x.n ≤ (encBDD x).length := by
  have := encVec_len x.target
  unfold encBDD; simp only [List.length_append]; omega
theorem nu_eq_nat (n : ℕ) : nu n = (((n + 1) ^ 4 : ℕ) : ℚ) := by
  unfold nu; push_cast; ring
theorem encRoundInput_len (x : BDDInput) :
    (encRoundInput (x, nu x.n)).length ≤ 2 * (encBDD x).length + 1 + ((encBDD x).length + 1) ^ 4 + 3 := by
  have hn := n_le_encBDD x
  unfold encRoundInput
  simp only [List.length_append]
  have h1 : (frame (encBDD x)).length ≤ 2 * (encBDD x).length + 1 := by
    have := encNat_len_le (encBDD x).length
    unfold frame; simp only [List.length_append, List.length_singleton]; omega
  have h2 : (encRat (nu x.n)).length ≤ ((encBDD x).length + 1) ^ 4 + 3 := by
    rw [nu_eq_nat]
    unfold encRat encInt
    simp only [Rat.num_natCast, Rat.den_natCast, List.length_append, List.length_cons,
      List.length_singleton, Int.natAbs_natCast, List.length_nil]
    have a := encNat_len_le ((x.n + 1) ^ 4)
    have b := encNat_len_le 1
    have c : (x.n + 1) ^ 4 ≤ ((encBDD x).length + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  omega
theorem poly_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial n x =>
      simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left x (Nat.pow_le_pow_left h n)
theorem rounds_bound (f : RoundInput → RoundData) (q : Polynomial ℕ)
    (hq : ∀ y, (encRoundData (f y)).length ≤ q.eval (encRoundInput y).length) (x : BDDInput) :
    hmax x.n + 2 + x.n * (bitsB (f (x, nu x.n)) + 1) ≤ (roundsPoly q).eval (encBDD x).length := by
  set L := (encBDD x).length
  have hn := n_le_encBDD x
  have hLo : (encRoundData (f (x, nu x.n))).length ≤
      (q.comp (2 * Polynomial.X + 1 + (Polynomial.X + 1) ^ 4 + 3)).eval L := by
    refine le_trans (hq _) ?_
    rw [Polynomial.eval_comp]
    apply poly_mono
    have := encRoundInput_len x
    simpa using this
  have hH := hmax_le_enc x.n L hn
  unfold roundsPoly bitsB
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  set Q := (q.comp (2 * Polynomial.X + 1 + (Polynomial.X + 1) ^ 4 + 3)).eval L
  have h1 : x.n * (8 * ((encRoundData (f (x, nu x.n))).length + 1) ^ 3 + 1) ≤ L * (8 * (Q + 1) ^ 3 + 1) :=
    Nat.mul_le_mul hn (by have := Nat.pow_le_pow_left (Nat.add_le_add_right hLo 1) 3; omega)
  have h2 : 2 * L * (2 * L + 1) = 2 * L * (2 * L + 1) := rfl
  omega
end ChvatalOneHard398.SAT.Dec
namespace ChvatalOneHard398.SAT.Dec
open ChvatalOneHard398.SAT OnlineCRS.Combine
open scoped BigOperators
theorem half_pow_le (n : ℕ) (hn : 1 ≤ n) : (3/2:ℝ)^n * (2:ℝ)^(((n:ℝ)+1)/2) ≤ 3^n := by
  rw [rpow_half]
  have h1 : Real.sqrt 2 ^ (n+1) ≤ Real.sqrt 2 ^ (2*n) :=
    pow_le_pow_right₀ (by rw [Real.le_sqrt] <;> norm_num) (by omega)
  have h2 : Real.sqrt 2 ^ (2*n) = 2^n := by
    rw [pow_mul, Real.sq_sqrt (by norm_num)]
  calc (3/2:ℝ)^n * Real.sqrt 2 ^ (n+1) ≤ (3/2:ℝ)^n * 2^n :=
        mul_le_mul_of_nonneg_left (h1.trans h2.le) (by positivity)
    _ = 3^n := by rw [← mul_pow]; norm_num
theorem small_E (x : BDDInput) (hP : BDDPromise x) (B' : Matrix (Fin x.n) (Fin x.n) ℚ)
    (v0 : Fin x.n → ℚ) (S : ℚ) (M0 : Matrix (Fin x.n) (Fin x.n) ℤ) (t' : Fin x.n → ℤ)
    (hS : 0 < S)
    (hlow : ((nu x.n : ℚ) : ℝ)*(3/2 : ℝ)^x.n ≤ (S : ℝ)*RegevLWE.SmoothingLB.lambda1 (qLattice x.basis))
    (hup : (S : ℝ)*RegevLWE.SmoothingLB.lambda1 (qLattice x.basis) ≤
      ((nu x.n : ℚ) : ℝ)*(3/2 : ℝ)^x.n*(2 : ℝ)^(((x.n : ℝ)+1)/2))
    (herr : ∀ (vstar : E x.n) (ystar : Fin x.n → ℤ),
      vstar ∈ qLattice x.basis →
      ‖qVec x.target-vstar‖ = latticeDist (qLattice x.basis) (qVec x.target) →
      vstar = qVec v0 + WithLp.toLp 2 (fun i => ∑ j, (B' i j : ℝ)*(ystar j : ℝ)) →
      ∀ i, |((t' i - ∑ j, M0 i j * ystar j : ℤ) : ℝ)| ≤
        (1+1/((nu x.n : ℚ) : ℝ))*(S : ℝ)*latticeDist (qLattice x.basis) (qVec x.target) +
        1/2 + 1/2*(3/2 : ℝ)^x.n) :
    ∀ (vstar : E x.n) (ystar : Fin x.n → ℤ),
      vstar ∈ qLattice x.basis →
      ‖qVec x.target-vstar‖ = latticeDist (qLattice x.basis) (qVec x.target) →
      vstar = qVec v0 + WithLp.toLp 2 (fun i => ∑ j, (B' i j : ℝ)*(ystar j : ℝ)) →
      ∀ i, |t' i - ∑ j, M0 i j * ystar j| ≤ (Ebox x.n : ℤ) := by
  intro vstar ystar hv hd heq i
  have h := herr vstar ystar hv hd heq i
  obtain ⟨hn0, _, hprom⟩ := hP
  rw [nu_cast] at hlow hup h
  have hνpos := nu_pos x.n
  have hSR : (0:ℝ) < S := by exact_mod_cast hS
  have hX : 0 < (S:ℝ) * RegevLWE.SmoothingLB.lambda1 (qLattice x.basis) :=
    lt_of_lt_of_le (by positivity) hlow
  have hlam0 : 0 ≤ RegevLWE.SmoothingLB.lambda1 (qLattice x.basis) := by
    by_contra hc; push_neg at hc; nlinarith
  have hρ0 : 0 ≤ latticeDist (qLattice x.basis) (qVec x.target) := by
    obtain ⟨vs, _, hvs⟩ := exists_closest x.basis (by assumption) (qVec x.target)
    rw [← hvs]; exact norm_nonneg _
  have hbdd : latticeDist (qLattice x.basis) (qVec x.target) ≤
      RegevLWE.SmoothingLB.lambda1 (qLattice x.basis) := by
    refine le_trans hprom ?_
    have : bddFactor x.n ≤ 1 := by
      unfold bddFactor
      have hx1 : (1:ℝ) ≤ x.n := by exact_mod_cast hn0
      have : (1:ℝ) ≤ (x.n:ℝ)^(5/2:ℝ) := Real.one_le_rpow hx1 (by norm_num)
      rw [div_le_one (by positivity)]; linarith
    nlinarith
  have hSρ : (S:ℝ) * latticeDist (qLattice x.basis) (qVec x.target) ≤ nuR x.n * 3^x.n := by
    have h1 : (S:ℝ) * latticeDist (qLattice x.basis) (qVec x.target) ≤
        (S:ℝ) * RegevLWE.SmoothingLB.lambda1 (qLattice x.basis) := mul_le_mul_of_nonneg_left hbdd hSR.le
    have h2 := half_pow_le x.n hn0
    have h3 : nuR x.n*(3/2 : ℝ)^x.n*(2 : ℝ)^(((x.n : ℝ)+1)/2) ≤ nuR x.n * 3^x.n := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hνpos.le
    linarith
  have hb : (1+1/nuR x.n)*(S : ℝ)*latticeDist (qLattice x.basis) (qVec x.target) + 1/2 +
      1/2*(3/2 : ℝ)^x.n ≤ ((Ebox x.n : ℕ) : ℝ) := by
    have e1 : (1+1/nuR x.n)*(S : ℝ)*latticeDist (qLattice x.basis) (qVec x.target) =
        (1+1/nuR x.n)*((S : ℝ)*latticeDist (qLattice x.basis) (qVec x.target)) := by ring
    have h4 : (1+1/nuR x.n)*((S : ℝ)*latticeDist (qLattice x.basis) (qVec x.target)) ≤
        (1+1/nuR x.n)*(nuR x.n * 3^x.n) := mul_le_mul_of_nonneg_left hSρ (by positivity)
    have e2 : (1+1/nuR x.n)*(nuR x.n * 3^x.n) = (nuR x.n + 1) * 3^x.n := by field_simp
    have h5 : (3/2:ℝ)^x.n ≤ 3^x.n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h6 : (1:ℝ) ≤ 3^x.n := one_le_pow₀ (by norm_num)
    have e3 : ((Ebox x.n : ℕ) : ℝ) = (nuR x.n + 2) * 3^x.n := by
      unfold Ebox nuR; push_cast; ring
    rw [e1, e3]; nlinarith
  have := le_trans h hb
  exact_mod_cast this
theorem decNext_small (N0 : ℕ) (f : RoundInput → RoundData) (x : BDDInput) (hist : List Bool)
    (h : x.n < N0) : decNext N0 f (x, hist) =
      .inr (smallOut (rszM x.n (f (x, nu x.n)).basis) (rszV x.n (f (x, nu x.n)).v0)
        (rszM x.n (f (x, nu x.n)).matrix) (rszV x.n (f (x, nu x.n)).target) x.target) := by
  unfold decNext; rw [if_pos h]
theorem decNext_large (N0 : ℕ) (f : RoundInput → RoundData) (x : BDDInput) (hist : List Bool)
    (h : ¬ x.n < N0) : decNext N0 f (x, hist) =
      coreLarge (rszM x.n (f (x, nu x.n)).basis) (rszV x.n (f (x, nu x.n)).v0)
        (rszM x.n (f (x, nu x.n)).matrix) (rszV x.n (f (x, nu x.n)).target)
        (hmax x.n) (bitsB (f (x, nu x.n))) hist := by
  unfold decNext; rw [if_neg h]
theorem dec_correct_main (f : RoundInput → RoundData)
    (hf_correct : ∀ x, 0 < x.1.n → x.1.basis.det ≠ 0 →
      Real.sqrt x.1.n < (x.2 : ℝ) → RoundCorrect x (f x))
    (hP16 : ∀ a : Params, a.Valid → Nonempty (assignments (latticeFormula a) ≃ candidateVectors a))
    (q : Polynomial ℕ) (hq : ∀ y, (encRoundData (f y)).length ≤ q.eval (encRoundInput y).length) :
    ∃ N0, (∀ orc x, ∃ v, (oracleRun (decAlg N0 f) orc x ((roundsPoly q).eval (encBDD x).length) []).output = some v) ∧
      SolvesBDDWith (decAlg N0 f) (roundsPoly q) ThinQuery ∧
      ∀ orc x, ∀ F ∈ (oracleRun (decAlg N0 f) orc x ((roundsPoly q).eval (encBDD x).length) []).queries,
        ConstructedQuery F := by
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 eventually_good
  refine ⟨N0, ?_, ?_, ?_⟩
  · intro orc x
    have hR := rounds_bound f q hq x
    by_cases hs : x.n < N0
    · apply run_terminates (decAlg N0 f) orc x (fun _ => 0) _ _ _ (by omega)
      intro hist F hF
      change decNext N0 f (x, hist) = _ at hF
      rw [decNext_small N0 f x hist hs] at hF; cases hF
    · apply run_terminates (decAlg N0 f) orc x
        (potential x.n (hmax x.n) (bitsB (f (x, nu x.n)))) _ _ _
      · unfold potential; simp; omega
      · intro hist F hF b
        change decNext N0 f (x, hist) = _ at hF
        rw [decNext_large N0 f x hist hs] at hF
        exact core_potential _ _ _ _ _ _ hist F hF b
  · intro orc horc x hP
    have hR := rounds_bound f q hq x
    obtain ⟨hn0, hdetB, _⟩ := hP
    have hν : Real.sqrt (x, nu x.n).1.n < (((x, nu x.n).2 : ℚ) : ℝ) := by
      show Real.sqrt x.n < ((nu x.n : ℚ) : ℝ)
      rw [nu_cast]; exact sqrt_lt_nu x.n
    obtain ⟨B', v0, S, M0, t', ho, _, hL, hv0, hS, hM0det, hlow, hup, hlam, herr⟩ :=
      hf_correct (x, nu x.n) hn0 hdetB hν
    have ho' : f (x, nu x.n) = ⟨x.n, B', v0, S, M0, t'⟩ := ho
    by_cases hs : x.n < N0
    · refine ⟨smallOut B' v0 M0 t' x.target, ?_, ?_⟩
      · have hfuel : 0 < (roundsPoly q).eval (encBDD x).length := by omega
        obtain ⟨k, hk⟩ : ∃ k, (roundsPoly q).eval (encBDD x).length = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hfuel).symm⟩
        rw [hk]
        have hnx : (decAlg N0 f).next (x, []) = .inr (smallOut B' v0 M0 t' x.target) := by
          change decNext N0 f (x, []) = _
          rw [decNext_small N0 f x [] hs, ho']
          simp only [rszM_self, rszV_self]
        simp only [oracleRun, hnx]
      · exact smallOut_correct x B' v0 M0 t' hdetB hL hv0 hM0det
          (small_E x ⟨hn0, hdetB, by assumption⟩ B' v0 S M0 t' hS hlow hup herr)
    · have hG := hN0 x.n (by omega)
      obtain ⟨ystar, hstar, h1, hH, hlt, hbox, hD, hcorr, he⟩ :=
        large_facts x ⟨hn0, hdetB, by assumption⟩ hG B' v0 S M0 t' hL hv0 hS hM0det hlow hup hlam herr
      have hy := ystar_range ⟨x.n, B', v0, S, M0, t'⟩ M0 rfl t' rfl hM0det ystar he
      have hA : ∀ hist, (decAlg N0 f).next (x, hist) =
          coreLarge B' v0 M0 t' (hmax x.n) (bitsB ⟨x.n, B', v0, S, M0, t'⟩) hist := by
        intro hist
        change decNext N0 f (x, hist) = _
        rw [decNext_large N0 f x hist hs, ho']
        simp only [rszM_self, rszV_self]
      obtain ⟨J, hJ, hrun⟩ := trace_large hn0 B' v0 M0 t' _ orc hP16 horc hD ystar hstar h1 hH hlt
        hbox hy (decAlg N0 f) x hA
      refine ⟨outVec B' v0 ystar, hrun _ ?_, hcorr⟩
      rw [ho'] at hR
      omega
  · intro orc x F hF
    obtain ⟨hist, hnext⟩ := run_queries (decAlg N0 f) orc x _ [] F hF
    change decNext N0 f (x, hist) = _ at hnext
    by_cases hs : x.n < N0
    · rw [decNext_small N0 f x hist hs] at hnext; cases hnext
    · have hG := hN0 x.n (by omega)
      have hn : 0 < x.n := by have := hG.1; omega
      rw [decNext_large N0 f x hist hs] at hnext
      unfold coreLarge at hnext
      split_ifs at hnext with h1 h2 h3 h4 h5
      · cases hnext
        exact ⟨_, base_valid _ _ _ hn (by omega) (by omega) (by omega), rfl⟩
      · cases hnext
        exact ⟨_, bit_valid _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega), rfl⟩
end ChvatalOneHard398.SAT.Dec
open ChvatalOneHard398.SAT
theorem solution (f : RoundInput → RoundData)
    (hf_correct : ∀ x, 0 < x.1.n → x.1.basis.det ≠ 0 →
      Real.sqrt x.1.n < (x.2 : ℝ) → RoundCorrect x (f x))
    (hP16 : ∀ a : Params, a.Valid → Nonempty (assignments (latticeFormula a) ≃ candidateVectors a))
    (q : Polynomial ℕ) (hq : ∀ y, (encRoundData (f y)).length ≤ q.eval (encRoundInput y).length) :
    ∃ N0, (∀ orc x, ∃ v, (oracleRun (ChvatalOneHard398.SAT.Dec.decAlg N0 f) orc x ((ChvatalOneHard398.SAT.Dec.roundsPoly q).eval (encBDD x).length) []).output = some v) ∧
      SolvesBDDWith (ChvatalOneHard398.SAT.Dec.decAlg N0 f) (ChvatalOneHard398.SAT.Dec.roundsPoly q) ThinQuery ∧
      ∀ orc x, ∀ F ∈ (oracleRun (ChvatalOneHard398.SAT.Dec.decAlg N0 f) orc x ((ChvatalOneHard398.SAT.Dec.roundsPoly q).eval (encBDD x).length) []).queries,
        ConstructedQuery F :=
  ChvatalOneHard398.SAT.Dec.dec_correct_main f hf_correct hP16 q hq
