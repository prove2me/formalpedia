-- Prove2me | solution 1 for EqTransfers.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:07:08.373841+00:00
-- url     : https://prove2.me/submissions/e1521213-cff0-4d33-a100-98ca79020518

import Definitions.hex_2e.hex_05.Def_EqTransfers_Algorithm1
open EqTransfers Finset
variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

private theorem uniform_ok (α : Type*) [Fintype α] [Nonempty α] :
    AGT.IsLottery (uniformLottery α) := by
  constructor
  · intro a; dsimp [uniformLottery]; positivity
  · simp [uniformLottery, nsmul_eq_mul, Fintype.card_ne_zero]

private theorem proj_spec {α : Type*} [Fintype α] [Nonempty α] (v : α → ℝ) :
    AGT.IsLottery (projSimplex v) ∧ ∀ z, AGT.IsLottery z →
      ∑ a, (projSimplex v a - v a)^2 ≤ ∑ a, (z a - v a)^2 := by
  apply Classical.epsilon_spec (p := fun y : α → ℝ => AGT.IsLottery y ∧ ∀ z, AGT.IsLottery z → ∑ a, (y a-v a)^2 ≤ ∑ a, (z a-v a)^2)
  obtain ⟨z,hz,hm⟩ := (isCompact_stdSimplex ℝ α).exists_isMinOn
    ⟨uniformLottery α, uniform_ok α⟩ (f := fun z => ∑ a, (z a - v a)^2) (by fun_prop)
  exact ⟨z,hz,fun w hw => hm hw⟩

private theorem mass_one (π : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π) :
    ∑ a, AGT.profileProb π a = 1 := by
  change (∑ s : ∀ j,S j, ∏ j, π j (s j)) = 1
  rw [← Fintype.prod_sum]
  simp_rw [fun j => (hπ j).2, prod_const_one]


private theorem explore_ok {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (π : ∀ i,S i → ℝ) (hp : AGT.IsMixedProfile π) :
    AGT.IsMixedProfile (explore γ π) := by
  intro i
  constructor
  · intro a; exact add_nonneg (mul_nonneg (sub_nonneg.mpr hγ1) ((hp i).1 a)) (by positivity)
  · simp [explore,sum_add_distrib,← mul_sum,(hp i).2,nsmul_eq_mul, Fintype.card_ne_zero, mul_div_cancel₀]

private theorem alg_ok (nbr : Fin N → Finset (Fin N)) (V : ∀ i j,S i → S j → ℝ)
    (η γ : ℝ) (T : ℕ) (w : Fin T → ∀ i,S i) (t : ℕ) :
    AGT.IsMixedProfile (alg1Pi nbr V η γ T w t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases t with _|_|t
    · exact fun i => uniform_ok _
    · exact fun i => uniform_ok _
    · rw [alg1Pi]; split
      · exact fun i => (proj_spec _).1
      · exact ih _ (by omega)

section
variable (nbr : Fin N → Finset (Fin N)) (V : ∀ i j,S i → S j → ℝ) (η γ : ℝ)
local notation "run" => alg1Pi nbr V η γ
local notation "prob" => alg1Prob nbr V η γ
local notation "E" => alg1Expect nbr V η γ
private theorem snoc_state (T : ℕ) (w : Fin T → ∀ i,S i) (s : ∀ i,S i) (t : ℕ) (ht : t ≤ T+1) :
    run (T+1) (Fin.snoc w s) t = run T w t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases t with _|_|t
    · rfl
    · rfl
    · simp only [alg1Pi, dif_pos (show t < T+1 by omega), dif_pos (show t < T by omega)]
      rw [ih _ (by omega) (by omega)]
      have hidx : (⟨t, by omega⟩ : Fin (T+1)) = (⟨t, by omega⟩ : Fin T).castSucc := rfl
      rw [hidx, Fin.snoc_castSucc]

private theorem snoc_prob (T : ℕ) (w : Fin T → ∀ i,S i) (s : ∀ i,S i) :
    prob (T+1) (Fin.snoc w s) =
      prob T w * AGT.profileProb (explore γ (run T w (T+1))) s := by
  rw [alg1Prob,Fin.prod_univ_castSucc]
  simp only [Fin.val_last, Fin.snoc_last, Fin.val_castSucc, Fin.snoc_castSucc]
  rw [snoc_state nbr V η γ _ _ _ _ le_rfl]
  congr 1
  apply prod_congr rfl; intro k _
  rw [snoc_state nbr V η γ _ _ _ _ (by omega)]

private theorem exp_snoc (T : ℕ) (f : (Fin (T+1) → ∀ i,S i) → ℝ) :
    E (T+1) f = E T (fun w => ∑ s, AGT.profileProb (explore γ (run T w (T+1))) s * f (Fin.snoc w s)) := by
  unfold alg1Expect
  rw [← (Fin.snocEquiv (fun _ : Fin (T+1) => ∀ i,S i)).sum_comp, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl; intro w _
  rw [mul_sum]
  apply sum_congr rfl; intro s _
  change prob (T+1) (Fin.snoc w s) * _ = _
  rw [snoc_prob, mul_assoc]; rfl

private theorem condExp (hγ : 0 < γ) (hγ1 : γ ≤ 1) (T : ℕ) (k : Fin T)
    (F : (∀ i,S i → ℝ) → (∀ i,S i) → ℝ) :
    E T (fun w => F (run T w (k.val+1)) (w k)) =
      E T (fun w => ∑ s, AGT.profileProb (explore γ (run T w (k.val+1))) s * F (run T w (k.val+1)) s) := by
  induction T with
  | zero => exact Fin.elim0 k
  | succ T ih =>
    rw [exp_snoc, exp_snoc]
    have hm (w : Fin T → ∀ i,S i) := mass_one _ (explore_ok hγ hγ1 _ (alg_ok nbr V η γ T w (T+1)))
    by_cases hk : k.val < T
    · let l : Fin T := ⟨k.val,hk⟩
      have he : k = l.castSucc := Fin.ext rfl
      rw [he]
      simp only [Fin.val_castSucc,Fin.snoc_castSucc,snoc_state nbr V η γ T _ _ _ (by omega : l.val+1 ≤ T+1),
        ← sum_mul, hm, one_mul]
      exact ih l
    · have he : k = Fin.last T := Fin.ext (by simp; omega)
      subst k
      simp only [Fin.val_last, Fin.snoc_last,snoc_state nbr V η γ T _ _ _ le_rfl, ← sum_mul, hm, one_mul]

private theorem exp_one (hγ : 0 < γ) (hγ1 : γ ≤ 1) (T : ℕ) : E T (fun _ => 1) = 1 := by
  induction T with
  | zero => simp [alg1Expect,alg1Prob]
  | succ T ih =>
    rw [exp_snoc]; simpa only [mul_one, fun w => mass_one _ (explore_ok hγ hγ1 _ (alg_ok nbr V η γ T w (T+1)))] using ih

private theorem prob_nn (hγ : 0 < γ) (hγ1 : γ ≤ 1) (T : ℕ) (w : Fin T → ∀ i,S i) : 0 ≤ prob T w :=
  prod_nonneg fun k _ => prod_nonneg fun i _ =>
    ((explore_ok hγ hγ1 _ (alg_ok nbr V η γ T w (k.val+1))) i).1 _
end

private theorem marginal (p : ∀ i,S i → ℝ) (hp : AGT.IsMixedProfile p) (i : Fin N) (f : S i → ℝ) :
    ∑ s, AGT.profileProb p s * f (s i) = ∑ a, p i a * f a := by
  classical
  let q := Function.update p i (fun a => p i a * f a)
  have he (s : ∀ i,S i) : AGT.profileProb p s * f (s i) = AGT.profileProb q s := by
    unfold AGT.profileProb
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => q j (s j)) (mem_univ i)]
    have hr : ∏ j ∈ univ.erase i, q j (s j) = ∏ j ∈ univ.erase i, p j (s j) := by
      apply prod_congr rfl; intro j hj; simp [q,Function.update_of_ne (mem_erase.mp hj).1]
    rw [hr]; simp [q]; ring
  simp_rw [he,AGT.profileProb]
  rw [← Fintype.prod_sum, ← mul_prod_erase _ _ (mem_univ i)]
  have hr : (∏ j ∈ univ.erase i, ∑ a, q j a) = 1 := by
    apply prod_eq_one; intro j hj; simpa [q,Function.update_of_ne (mem_erase.mp hj).1] using (hp j).2
  simp [hr,q]

theorem solution (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
    (V : ∀ i j, S i → S j → ℝ) (hP : IsPolymatrix u nbr V) (hsym : IsSymmetricNbr nbr)
    (T : ℕ) (γ η : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 < η) (k : Fin T) :
    alg1Expect nbr V η γ T
        (fun w => sqNorm (estimate nbr V γ (alg1Pi nbr V η γ T w ((k : ℕ) + 1)) (w k))) ≤
      ((maxActions S : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 / γ := by
  classical
  let A : ℝ := maxActions S
  let B : ℝ := A^2 * (N : ℝ)^3 / γ
  have hcond (x : ∀ i,S i → ℝ) (hx : AGT.IsMixedProfile x) :
      ∑ s, AGT.profileProb (explore γ x) s * sqNorm (estimate nbr V γ x s) ≤ B := by
    let p := explore γ x
    have hp := explore_ok hγ0 hγ1 x hx
    have hlow (i : Fin N) (a : S i) : γ / (Fintype.card (S i) : ℝ) ≤ p i a :=
      le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hγ1) ((hx i).1 a))
    have hpos (i : Fin N) (a : S i) : 0 < p i a := (div_pos hγ0 (by positivity)).trans_le (hlow i a)
    have hpay (i : Fin N) (s : ∀ j,S j) : ∑ j ∈ nbr i,
        (V i j (s i) (s j) + edgePayment V j i (s j) (s i)) ≤ N := by
      rw [sum_add_distrib, ← hP.2.2.1 i s]
      have hedge (j) (hj : j ∈ nbr i) : edgePayment V j i (s j) (s i) ≤ 1 := by
        have hv := hP.2.1 j i ((hsym i j).1 hj) (s j)
        apply sub_le_iff_le_add.mpr
        linarith [show (0:ℝ) ≤ univ.inf' univ_nonempty (fun a => V j i (s j) a) from
          (le_inf'_iff _ _).mpr (fun a _ => (hv a).1), (hv (s i)).2]
      have hnb : (nbr i).card < N := by
        simpa using card_lt_card (ssubset_univ_iff.mpr (fun (he : nbr i = univ) => hP.1 i (by rw [he]; exact mem_univ i)))
      have hs := sum_le_sum hedge
      simp only [sum_const, nsmul_eq_mul, mul_one] at hs
      linarith [show ((nbr i).card : ℝ) + 1 ≤ N by exact_mod_cast hnb, (hP.2.2.2 i s).2]
    have hsq (i : Fin N) (s : ∀ j,S j) : (∑ a, (estimate nbr V γ x s i a)^2) ≤ ((N:ℝ)/p i (s i))^2 := by
      simp only [estimate, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_ite_eq', mem_univ, if_true]
      apply pow_le_pow_left₀
      · apply mul_nonneg (div_nonneg zero_le_one (hpos i _).le)
        apply sum_nonneg; intro j hj
        exact add_nonneg (hP.2.1 _ _ hj _ _).1 (sub_nonneg.mpr (inf'_le _ (mem_univ _)))
      · simpa [div_eq_inv_mul] using mul_le_mul_of_nonneg_left (hpay i s) (inv_nonneg.mpr (hpos i _).le)
    calc
      _ ≤ ∑ s, ∑ i, AGT.profileProb p s * ((N:ℝ)/p i (s i))^2 := by
        apply sum_le_sum; intro s _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hsq i s) (prod_nonneg fun j _ => (hp j).1 _)
      _ = ∑ i, ∑ a, p i a * ((N:ℝ)/p i a)^2 := by rw [sum_comm]; exact sum_congr rfl fun i _ => marginal p hp i (fun a => ((N:ℝ)/p i a)^2)
      _ ≤ ∑ _ : Fin N, (N : ℝ)^2 * A^2 / γ := by
        apply sum_le_sum; intro i _
        have cardle : (Fintype.card (S i) : ℝ) ≤ A := by dsimp [A,maxActions]; exact_mod_cast le_sup (f := fun j => Fintype.card (S j)) (mem_univ i)
        calc
          _ ≤ ∑ _ : S i, (N : ℝ)^2 * A / γ := by
            apply sum_le_sum; intro a _
            have hden := (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card (S i))).mp (hlow i a)
            have hd : γ ≤ p i a * A := hden.trans (mul_le_mul_of_nonneg_left cardle (hpos i a).le)
            field_simp [ne_of_gt (hpos i a), ne_of_gt hγ0]
            apply (div_le_iff₀ (hpos i a)).mpr
            nlinarith [mul_nonneg (sq_nonneg (N:ℝ)) (sub_nonneg.mpr hd)]
          _ ≤ _ := by
            simp only [sum_const,card_univ,nsmul_eq_mul]
            calc
              _ ≤ A * ((N:ℝ)^2*A/γ) := by gcongr
              _ = _ := by ring
      _ = B := by simp [B,nsmul_eq_mul]; ring
  rw [condExp nbr V η γ hγ0 hγ1 T k (fun x s => sqNorm (estimate nbr V γ x s))]
  have hmass := exp_one nbr V η γ hγ0 hγ1 T
  unfold alg1Expect at hmass ⊢
  simp only [mul_one] at hmass
  calc
    _ ≤ ∑ w, alg1Prob nbr V η γ T w * B := sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (hcond _ (alg_ok nbr V η γ T w _)) (prob_nn nbr V η γ hγ0 hγ1 T w)
    _ = B := by rw [← sum_mul,hmass,one_mul]
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
      norm_num [B,A,Real.rpow_natCast]
