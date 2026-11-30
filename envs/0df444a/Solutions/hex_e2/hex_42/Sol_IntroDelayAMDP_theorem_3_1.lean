-- Prove2me | solution 1 for IntroDelayAMDP.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:38:43.477627+00:00
-- url     : https://prove2.me/submissions/98d9511a-f411-4420-ab64-a45cb3f168cf

import Mathlib
import Theorems.hex_c9.hex_28.Thm_IntroDelayAMDP_eq_1
import Theorems.hex_a4.hex_8a.Thm_IntroDelayAMDP_lemma_A_1
import Theorems.hex_5e.hex_2f.Thm_IntroDelayAMDP_lemma_A_7
import Theorems.hex_e3.hex_73.Thm_IntroDelayAMDP_lemma_A_9
import Theorems.hex_50.hex_7f.Thm_IntroDelayAMDP_lemma_A_10
import Theorems.hex_68.hex_3f.Thm_IntroDelayAMDP_lemma_A_11
import Theorems.hex_32.hex_ac.Thm_IntroDelayAMDP_lemma_A_14
import Theorems.hex_ff.hex_f7.Thm_IntroDelayAMDP_lemma_A_15
import Definitions.hex_f7.hex_c1.Def_IntroDelayAMDP_bias1
import Definitions.hex_c3.hex_8d.Def_IntroDelayAMDP_bias2
import Definitions.hex_a9.hex_18.Def_IntroDelayAMDP_regTerm
import Definitions.hex_4f.hex_fb.Def_IntroDelayAMDP_bonusTerm
import Definitions.hex_9a.hex_c5.Def_IntroDelayAMDP_bonus1
import Definitions.hex_01.hex_26.Def_IntroDelayAMDP_bonus2
import Definitions.hex_ed.hex_6d.Def_IntroDelayAMDP_alg1Bonus
import Definitions.hex_88.hex_df.Def_IntroDelayAMDP_IsPolicy


namespace IntroDelayAMDP.MainAux

open IntroDelayAMDP

theorem valueIter_sum {St A : Type} [Fintype St] [Fintype A] (P : St → A → St → ℝ)
    (ℓ : ℕ → St → A → ℝ) (π : St → A → ℝ) (K : ℕ) :
    ∀ n s, valueIter P (fun s a => ∑ k ∈ Finset.range K, ℓ k s a) π n s =
      ∑ k ∈ Finset.range K, valueIter P (ℓ k) π n s := by
  intro n
  induction n with
  | zero => intro s; simp [valueIter]
  | succ n ih =>
    intro s
    simp only [valueIter, ih]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s' _ => ?_)
    rw [Finset.mul_sum]

/-- minimal value recursion -/
noncomputable def W {St A : Type} [Fintype St] [Fintype A] [Nonempty A] (P : St → A → St → ℝ)
    (c : St → A → ℝ) : ℕ → St → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun s => Finset.univ.inf' Finset.univ_nonempty
      (fun a => c s a + ∑ s', P s a s' * W P c n s')

theorem W_le {St A : Type} [Fintype St] [Fintype A] [Nonempty A] (P : St → A → St → ℝ)
    (hP0 : ∀ s a s', 0 ≤ P s a s') (c : St → A → ℝ) (π : St → A → ℝ) (hπ : IsPolicy π) :
    ∀ n s, W P c n s ≤ valueIter P c π n s := by
  intro n
  induction n with
  | zero => intro s; simp [W, valueIter]
  | succ n ih =>
    intro s
    simp only [W, valueIter]
    have h1 : ∀ a, Finset.univ.inf' Finset.univ_nonempty
        (fun a => c s a + ∑ s', P s a s' * W P c n s') ≤ c s a + ∑ s', P s a s' * valueIter P c π n s' := by
      intro a
      refine le_trans (Finset.inf'_le _ (Finset.mem_univ a)) ?_
      gcongr with s' _
      · exact hP0 s a s'
      · exact ih s'
    calc Finset.univ.inf' Finset.univ_nonempty (fun a => c s a + ∑ s', P s a s' * W P c n s')
        = ∑ a, π s a * Finset.univ.inf' Finset.univ_nonempty
            (fun a => c s a + ∑ s', P s a s' * W P c n s') := by
          rw [← Finset.sum_mul, (hπ s).2, one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h1 a) ((hπ s).1 a))

theorem exists_opt_policy {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (c : St → A → ℝ) :
    ∃ πs : St → A → ℝ, IsPolicy πs ∧ ∀ π, IsPolicy π → vFun L P c πs L.s0 ≤ vFun L P c π L.s0 := by
  classical
  have hex : ∀ s, ∃ a, Finset.univ.inf' Finset.univ_nonempty
      (fun a => c s a + ∑ s', P s a s' * W P c (H - L.layer s - 1) s') =
        c s a + ∑ s', P s a s' * W P c (H - L.layer s - 1) s' := by
    intro s
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
      (fun a => c s a + ∑ s', P s a s' * W P c (H - L.layer s - 1) s')
    exact ⟨a, ha⟩
  choose astar hastar using hex
  let πs : St → A → ℝ := fun s a => if a = astar s then 1 else 0
  have hπs : IsPolicy πs := by
    intro s
    refine ⟨fun a => by simp only [πs]; split_ifs <;> norm_num, ?_⟩
    simp [πs]
  refine ⟨πs, hπs, fun π hπ => ?_⟩
  have key : ∀ n s, H - L.layer s = n → valueIter P c πs n s = W P c n s := by
    intro n
    induction n with
    | zero => intro s _; simp [valueIter, W]
    | succ n ih =>
      intro s hs
      simp only [valueIter, W]
      have hn : H - L.layer s - 1 = n := by omega
      have hs' := hastar s
      rw [hn] at hs'
      have : ∑ a, πs s a * (c s a + ∑ s', P s a s' * valueIter P c πs n s') =
          c s (astar s) + ∑ s', P s (astar s) s' * valueIter P c πs n s' := by
        rw [Finset.sum_eq_single (astar s)]
        · simp [πs]
        · intro b _ hb; simp [πs, hb]
        · simp
      rw [this, hs']
      congr 1
      refine Finset.sum_congr rfl (fun s' _ => ?_)
      by_cases h0 : P s (astar s) s' = 0
      · simp [h0]
      · have hl := hP.2.1 s (astar s) s' h0
        rw [ih s' (by omega)]
  have h1 := key H L.s0 (by rw [L.layer_s0]; simp)
  have h2 := W_le P hP.1 c π hπ H L.s0
  simp only [vFun, L.layer_s0, Nat.sub_zero]
  rw [h1]; exact h2

theorem regret_le_opt {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (K : ℕ) :
    ∃ πs : St → A → ℝ, IsPolicy πs ∧ ∀ (πk : ℕ → St → A → ℝ) (π : St → A → ℝ), IsPolicy π →
      regret L P ℓ πk π K ≤ regret L P ℓ πk πs K := by
  obtain ⟨πs, hπs, hopt⟩ := exists_opt_policy L P hP (fun s a => ∑ k ∈ Finset.range K, ℓ k s a)
  refine ⟨πs, hπs, fun πk π hπ => ?_⟩
  have h := hopt π hπ
  simp only [vFun, valueIter_sum] at h
  simp only [regret, vFun, Finset.sum_sub_distrib]
  linarith

theorem regret_decomp {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (ω : Tape St A K H) (πstar : St → A → ℝ) :
    regret L P ℓ (alg1Policy L P ℓ p ω) πstar K =
      bias1 L P ℓ p ω πstar + bias2 L P ℓ p ω πstar + regTerm L P ℓ p ω πstar +
        bonusTerm L P ℓ p ω πstar := by
  rw [eq_1 L P hP ℓ (alg1Policy L P ℓ p ω) πstar K]
  simp only [bias1, bias2, regTerm, bonusTerm, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  ring

theorem bonus_split {St A : Type} [Fintype A] (c1 η θ : ℝ) (H : ℕ) (π : St → A → ℝ)
    (q : St → A → ℝ) (s : St) :
    bonus c1 η θ H π q s = bonus2 θ H π q s + 1 / 2 * bonus1 c1 η θ H π q s +
      1 / 2 * bonus1 c1 η θ H π q s := by
  simp only [bonus, bonus1, bonus2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases h : θ ≤ q s a
  · have h' : ¬ q s a < θ := not_lt.2 h
    simp only [h, h', if_true, if_false]; ring
  · have h' : q s a < θ := lt_of_not_ge h
    simp only [h, h', if_true, if_false]; ring

theorem card_ge_H {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H : ℕ}
    (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P) :
    H ≤ Fintype.card St := by
  classical
  have hex : ∀ h, h < H → ∃ s, L.layer s = h := by
    intro h
    induction h with
    | zero => intro _; exact ⟨L.s0, L.layer_s0⟩
    | succ h ih =>
      intro hh
      obtain ⟨s, hs⟩ := ih (by omega)
      obtain ⟨a⟩ := (inferInstance : Nonempty A)
      have hsum := hP.2.2 s a (by omega)
      by_contra hno
      push Not at hno
      have : ∑ s', P s a s' = 0 := by
        refine Finset.sum_eq_zero (fun s' _ => ?_)
        by_contra h0
        exact hno s' (by rw [hP.2.1 s a s' h0, hs])
      linarith
  choose f hf using hex
  let g : Fin H → St := fun i => f i i.2
  have hg : Function.Injective g := by
    intro i j hij
    have := congrArg L.layer hij
    simp only [g, hf] at this
    exact Fin.ext this
  simpa using Fintype.card_le_of_injective g hg

end IntroDelayAMDP.MainAux


namespace IntroDelayAMDP.MainAux

theorem one_le_logC (C : ℝ) (hC : 100 ≤ C) : 1 ≤ Real.log C := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem log16_le : Real.log 16 ≤ 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  nlinarith [sq_nonneg (Real.exp 1)]

theorem one_le_mul4 (S A H K : ℝ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 1 ≤ H) (hK : 1 ≤ K) :
    1 ≤ S * A * H * K := by
  have h1 : 1 ≤ S * A := one_le_mul_of_one_le_of_one_le hS hA
  have h2 : 1 ≤ S * A * H := one_le_mul_of_one_le_of_one_le h1 hH
  exact one_le_mul_of_one_le_of_one_le h2 hK

theorem iota_bounds (lC Lg ι : ℝ) (hlC : 1 ≤ lC) (hLg : 0 ≤ Lg) (hι : ι = 2 * lC + 2 * Lg) :
    2 ≤ ι ∧ ι ≤ (2 * (lC + 1)) * (1 + Lg) := by
  subst hι
  constructor
  · linarith
  · have : 0 ≤ lC * Lg := mul_nonneg (by linarith) hLg
    nlinarith

theorem beta_bound (S A H K δ : ℝ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    0 ≤ Real.log (16 * S ^ 2 * A * K / δ) ∧
      Real.log (16 * S ^ 2 * A * K / δ) ≤ 3 * (1 + Real.log (S * A * H * K / δ)) := by
  have hS2 : 1 ≤ S ^ 2 := one_le_pow₀ hS
  have h1 : 1 ≤ S ^ 2 * A * K := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hS2 hA) hK
  have hpos : 0 < 16 * S ^ 2 * A * K / δ := by positivity
  constructor
  · apply Real.log_nonneg; rw [le_div_iff₀ hδ]; nlinarith
  · have hX : 0 < S * A * H * K / δ := by positivity
    have hle : 16 * S ^ 2 * A * K / δ ≤ 16 * (S * A * H * K / δ) ^ 2 := by
      have hH2 : 1 ≤ H ^ 2 := one_le_pow₀ hH
      have hAHK : 1 ≤ A * H ^ 2 * K :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hH2) hK
      have e1 : 16 * (S * A * H * K / δ) ^ 2 = (16 * S ^ 2 * A * K / δ) * ((A * H ^ 2 * K) / δ) := by
        field_simp
      rw [e1]
      have : 1 ≤ (A * H ^ 2 * K) / δ := by rw [le_div_iff₀ hδ]; linarith
      nlinarith
    calc Real.log (16 * S ^ 2 * A * K / δ) ≤ Real.log (16 * (S * A * H * K / δ) ^ 2) :=
          Real.log_le_log hpos hle
      _ = Real.log 16 + 2 * Real.log (S * A * H * K / δ) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ 3 * (1 + Real.log (S * A * H * K / δ)) := by
          have := log16_le
          have : 0 ≤ Real.log (S * A * H * K / δ) := by
            apply Real.log_nonneg; rw [le_div_iff₀ hδ]
            have := one_le_mul4 S A H K hS hA hH hK; linarith
          linarith

theorem logA_bound (S A H K δ : ℝ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hδ : 0 < δ) (hδ1 : δ < 1) : Real.log A ≤ 1 + Real.log (S * A * H * K / δ) := by
  have : A ≤ S * A * H * K / δ := by
    rw [le_div_iff₀ hδ]
    have h1 : A ≤ S * A := le_mul_of_one_le_left (by linarith) hS
    have h2 : S * A ≤ S * A * H := le_mul_of_one_le_right (by positivity) hH
    have h3 : S * A * H ≤ S * A * H * K := le_mul_of_one_le_right (by positivity) hK
    have h4 : A * δ ≤ A := by nlinarith
    linarith
  have := Real.log_le_log (by linarith) this
  linarith

theorem inv_min_le (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 1 / min x y ≤ 1 / x + 1 / y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]; have : 0 < 1 / y := by positivity
    linarith
  · rw [min_eq_right h]; have : 0 < 1 / x := by positivity
    linarith

theorem sqrt_ids (N0 D0 : ℝ) (hN : 0 < N0) (hD : 0 < D0) :
    N0 / Real.sqrt (N0 / D0) = Real.sqrt (N0 * D0) ∧ Real.sqrt (N0 / D0) * D0 = Real.sqrt (N0 * D0) := by
  have hq : 0 < Real.sqrt (N0 / D0) := by positivity
  have hsq : Real.sqrt (N0 / D0) * Real.sqrt (N0 * D0) = N0 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : N0 / D0 * (N0 * D0) = N0 ^ 2 := by field_simp
    rw [this, Real.sqrt_sq hN.le]
  have hsq2 : Real.sqrt (N0 / D0) * D0 = Real.sqrt (N0 * D0) := by
    have h1 : Real.sqrt (N0 / D0) * D0 * Real.sqrt (N0 * D0) = N0 * D0 := by
      rw [mul_comm (Real.sqrt (N0 / D0)) D0, mul_assoc, hsq]; ring
    have h2 : Real.sqrt (N0 * D0) * Real.sqrt (N0 * D0) = N0 * D0 :=
      Real.mul_self_sqrt (by positivity)
    have hp : 0 < Real.sqrt (N0 * D0) := by positivity
    have := h1.trans h2.symm
    exact mul_right_cancel₀ hp.ne' this
  refine ⟨?_, hsq2⟩
  rw [div_eq_iff hq.ne']
  rw [mul_comm]; exact hsq.symm

theorem sqrt_bound (k3 Λ H S A K N0 D0 : ℝ) (hk3 : 0 ≤ k3) (hΛ : 1 ≤ Λ) (hH : 1 ≤ H)
    (hSAK : 0 ≤ S * A * K) (hN : 0 ≤ N0) (hD : 0 ≤ D0)
    (hND : N0 * D0 ≤ k3 * Λ ^ 6 * H ^ 5 * (S * A * K)) :
    Real.sqrt (N0 * D0) ≤ Real.sqrt k3 * Λ ^ 6 * (H ^ (5 / 2 : ℝ) * Real.sqrt (S * A * K)) := by
  have hH52 : Real.sqrt (H ^ 5) = H ^ (5 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hΛ3 : Real.sqrt (Λ ^ 6) ≤ Λ ^ 6 := by
    have : Real.sqrt (Λ ^ 6) = Λ ^ 3 := by
      rw [show Λ ^ 6 = (Λ ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [this]
    have : 1 ≤ Λ ^ 3 := one_le_pow₀ hΛ
    have : Λ ^ 6 = Λ ^ 3 * Λ ^ 3 := by ring
    nlinarith
  calc Real.sqrt (N0 * D0) ≤ Real.sqrt (k3 * Λ ^ 6 * H ^ 5 * (S * A * K)) := Real.sqrt_le_sqrt hND
    _ = Real.sqrt k3 * Real.sqrt (Λ ^ 6) * (Real.sqrt (H ^ 5) * Real.sqrt (S * A * K)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity)]; ring
    _ ≤ Real.sqrt k3 * Λ ^ 6 * (H ^ (5 / 2 : ℝ) * Real.sqrt (S * A * K)) := by
        rw [hH52]; gcongr

/-- collecting the `1/η` terms -/
theorem collect (c9 c10 c11 c15 ι ν η x y H S A K logA β R N0 D0 Q : ℝ)
    (h9 : 0 ≤ c9) (h10 : 0 ≤ c10) (h11 : 0 ≤ c11) (h15 : 0 ≤ c15) (hι1 : 1 ≤ ι) (hν : ν = 10 * ι ^ 2)
    (hlogA : 0 ≤ logA) (hH : 1 ≤ H) (hηp : 0 < η) (hηy : η ≤ y) (hinv : 1 / η ≤ 1 / x + 1 / y)
    (hN0 : N0 = H * logA + ι ^ 3) (hD0 : D0 = H ^ 3 * (ν + H) * ι * S * A * K)
    (hH5 : H ^ 5 * K ≤ D0) (hyD : y * D0 = Q) (hNy : N0 / y = Q) (hD0p : 0 ≤ D0) (hK0 : 0 ≤ K)
    (hR : R ≤ c9 * ι / η + c10 * ν * ι / η + (H * logA / η + 2 * η * H ^ 5 * K + c11 * (1 / η + H)) +
        c15 * (η * H ^ 3 * (ν + H) * ι * S * A * K + H ^ 4 * S ^ 2 * A * β * ι)) :
    R ≤ (c9 + 10 * c10 + 1 + c11) * (N0 / x + Q) + 2 * Q + c11 * H + c15 * Q +
      c15 * (H ^ 4 * S ^ 2 * A * β * ι) := by
  have hι3 : ι ≤ ι ^ 3 := by nlinarith
  have hι31 : 1 ≤ ι ^ 3 := one_le_pow₀ hι1
  have hHl : 0 ≤ H * logA := mul_nonneg (by linarith) hlogA
  have hnum : c9 * ι + c10 * ν * ι + H * logA + c11 ≤ (c9 + 10 * c10 + 1 + c11) * N0 := by
    rw [hN0, hν]
    have a1 : c9 * ι ≤ c9 * ι ^ 3 := mul_le_mul_of_nonneg_left hι3 h9
    have a2 : c11 ≤ c11 * ι ^ 3 := by nlinarith
    have a3 : 0 ≤ (c9 + 10 * c10 + c11) * (H * logA) := by positivity
    have a4 : 0 ≤ ι ^ 3 := by positivity
    nlinarith
  have hN0p : 0 ≤ N0 := by rw [hN0]; have := pow_nonneg (show (0:ℝ) ≤ ι by linarith) 3; linarith
  have e1 : c9 * ι / η + c10 * ν * ι / η + H * logA / η + c11 * (1 / η) =
      (c9 * ι + c10 * ν * ι + H * logA + c11) * (1 / η) := by ring
  have hk : 0 ≤ c9 + 10 * c10 + 1 + c11 := by linarith
  have e2 : (c9 * ι + c10 * ν * ι + H * logA + c11) * (1 / η) ≤
      (c9 + 10 * c10 + 1 + c11) * (N0 / x + Q) := by
    have hη1 : 0 ≤ 1 / η := by positivity
    calc (c9 * ι + c10 * ν * ι + H * logA + c11) * (1 / η)
        ≤ (c9 + 10 * c10 + 1 + c11) * N0 * (1 / η) := mul_le_mul_of_nonneg_right hnum hη1
      _ ≤ (c9 + 10 * c10 + 1 + c11) * N0 * (1 / x + 1 / y) :=
          mul_le_mul_of_nonneg_left hinv (mul_nonneg hk hN0p)
      _ = (c9 + 10 * c10 + 1 + c11) * (N0 / x + N0 / y) := by ring
      _ = (c9 + 10 * c10 + 1 + c11) * (N0 / x + Q) := by rw [hNy]
  have e3 : 2 * η * H ^ 5 * K ≤ 2 * Q := by
    have : η * (H ^ 5 * K) ≤ y * D0 :=
      mul_le_mul hηy hH5 (by positivity) (le_trans hηp.le hηy)
    calc 2 * η * H ^ 5 * K = 2 * (η * (H ^ 5 * K)) := by ring
      _ ≤ 2 * (y * D0) := by linarith
      _ = 2 * Q := by rw [hyD]
  have e4 : c15 * (η * H ^ 3 * (ν + H) * ι * S * A * K) ≤ c15 * Q := by
    apply mul_le_mul_of_nonneg_left _ h15
    calc η * H ^ 3 * (ν + H) * ι * S * A * K = η * D0 := by rw [hD0]; ring
      _ ≤ y * D0 := mul_le_mul_of_nonneg_right hηy hD0p
      _ = Q := hyD
  have : R ≤ (c9 * ι + c10 * ν * ι + H * logA + c11) * (1 / η) + 2 * η * H ^ 5 * K + c11 * H +
      c15 * (η * H ^ 3 * (ν + H) * ι * S * A * K) + c15 * (H ^ 4 * S ^ 2 * A * β * ι) := by
    rw [← e1]; linarith
  linarith

theorem H5_le (H S A K ν ι : ℝ) (hH : 1 ≤ H) (hHS : H ≤ S) (hA : 1 ≤ A) (hK : 1 ≤ K)
    (hν : 0 ≤ ν) (hι : 1 ≤ ι) : H ^ 5 * K ≤ H ^ 3 * (ν + H) * ι * S * A * K := by
  have h1 : H ≤ ν + H := by linarith
  have h2 : H * H ≤ (ν + H) * S := mul_le_mul h1 hHS (by linarith) (by linarith)
  have h3 : (ν + H) * S ≤ (ν + H) * ι * S * A := by
    have : 0 ≤ (ν + H) * S := by nlinarith
    have h4 : 1 ≤ ι * A := one_le_mul_of_one_le_of_one_le hι hA
    calc (ν + H) * S = (ν + H) * S * 1 := by ring
      _ ≤ (ν + H) * S * (ι * A) := mul_le_mul_of_nonneg_left h4 this
      _ = (ν + H) * ι * S * A := by ring
  have : H ^ 5 * K = H ^ 3 * K * (H * H) := by ring
  rw [this]
  have : H ^ 3 * (ν + H) * ι * S * A * K = H ^ 3 * K * ((ν + H) * ι * S * A) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (le_trans h2 h3) (by positivity)

theorem lam_bounds (H logA ι ν κ Λ : ℝ) (hH : 1 ≤ H) (hlogA : logA ≤ Λ) (hlogA0 : 0 ≤ logA)
    (hι0 : 0 ≤ ι) (hιΛ : ι ≤ κ * Λ) (hκ : 1 ≤ κ) (hΛ : 1 ≤ Λ) (hν : ν = 10 * ι ^ 2) :
    H * logA + ι ^ 3 ≤ (1 + κ ^ 3) * H * Λ ^ 3 ∧ ν + H ≤ (10 * κ ^ 2 + 1) * H * Λ ^ 2 := by
  have hΛ3 : Λ ≤ Λ ^ 3 := le_self_pow₀ hΛ (by norm_num)
  have hκΛ : 0 ≤ κ * Λ := by positivity
  constructor
  · have h1 : H * logA ≤ H * Λ ^ 3 := mul_le_mul_of_nonneg_left (le_trans hlogA hΛ3) (by linarith)
    have h2 : ι ^ 3 ≤ (κ * Λ) ^ 3 := pow_le_pow_left₀ hι0 hιΛ 3
    have h3 : (κ * Λ) ^ 3 ≤ κ ^ 3 * H * Λ ^ 3 := by
      rw [mul_pow]
      have : 0 ≤ κ ^ 3 * Λ ^ 3 := by positivity
      nlinarith
    nlinarith
  · rw [hν]
    have h2 : ι ^ 2 ≤ (κ * Λ) ^ 2 := pow_le_pow_left₀ hι0 hιΛ 2
    have hH1 : H ≤ H * Λ ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hΛ)
    have h3 : 10 * (κ * Λ) ^ 2 ≤ 10 * κ ^ 2 * H * Λ ^ 2 := by
      rw [mul_pow]
      have : 0 ≤ κ ^ 2 * Λ ^ 2 := by positivity
      nlinarith
    nlinarith

theorem final_combine (k1 k2 sk3 c11 c15 κ Λ U V Q T1 R B : ℝ) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2)
    (hsk : 0 ≤ sk3) (h11 : 0 ≤ c11) (h15 : 0 ≤ c15) (hκ : 0 ≤ κ) (hΛ6 : 0 ≤ Λ ^ 6) (hU : 0 ≤ U)
    (hV : 0 ≤ V) (hT1 : T1 ≤ k2 * Λ ^ 6 * V) (hQ : Q ≤ sk3 * Λ ^ 6 * U)
    (hT3 : c11 * B ≤ c11 * Λ ^ 6 * V) (hT5 : c15 * R ≤ 3 * c15 * κ * Λ ^ 6 * V) (X : ℝ)
    (hX : X ≤ k1 * (T1 + Q) + 2 * Q + c11 * B + c15 * Q + c15 * R) :
    X ≤ (k1 * k2 + (k1 + 2 + c15) * sk3 + c11 + 3 * c15 * κ + 1) * Λ ^ 6 * (U + V) := by
  have a1 : k1 * (T1 + Q) ≤ k1 * (k2 * Λ ^ 6 * V + sk3 * Λ ^ 6 * U) :=
    mul_le_mul_of_nonneg_left (add_le_add hT1 hQ) hk1
  have a2 : (2 + c15) * Q ≤ (2 + c15) * (sk3 * Λ ^ 6 * U) := mul_le_mul_of_nonneg_left hQ (by linarith)
  have e : (k1 * k2 + (k1 + 2 + c15) * sk3 + c11 + 3 * c15 * κ + 1) * Λ ^ 6 * (U + V) =
      k1 * (k2 * Λ ^ 6 * V + sk3 * Λ ^ 6 * U) + (2 + c15) * (sk3 * Λ ^ 6 * U) +
        c11 * Λ ^ 6 * V + 3 * c15 * κ * Λ ^ 6 * V +
        (Λ ^ 6 * (U + V) + k1 * k2 * Λ ^ 6 * U + (c11 + 3 * c15 * κ) * Λ ^ 6 * U +
          (k1 + 2 + c15) * sk3 * Λ ^ 6 * V) := by ring
  have hpos : 0 ≤ Λ ^ 6 * (U + V) + k1 * k2 * Λ ^ 6 * U + (c11 + 3 * c15 * κ) * Λ ^ 6 * U +
      (k1 + 2 + c15) * sk3 * Λ ^ 6 * V := by positivity
  rw [e]
  linarith

/-- abstract arithmetic for the final bound -/
theorem arith_core (C : ℝ) (hC : 100 ≤ C) (c9 c10 c11 c15 : ℝ) (h9 : 0 ≤ c9) (h10 : 0 ≤ c10)
    (h11 : 0 ≤ c11) (h15 : 0 ≤ c15) :
    ∃ c > (0 : ℝ), ∀ (S A H K δ ι ν η β R : ℝ), 1 ≤ S → 1 ≤ A → 1 ≤ H → H ≤ S → 1 ≤ K →
      0 < δ → δ < 1 →
      ι = 2 * Real.log (C * S * A * H * K / δ) → ν = 10 * ι ^ 2 →
      η = min (1 / (C ^ 3 * H ^ 2 * (ν + H) * (ι + 0)))
        (Real.sqrt ((H * Real.log A + ι ^ 3) / (H ^ 3 * (ν + H) * ι * S * A * K))) →
      β = Real.log (16 * S ^ 2 * A * K / δ) →
      R ≤ c9 * ι / η + c10 * ν * ι / η + (H * Real.log A / η + 2 * η * H ^ 5 * K + c11 * (1 / η + H)) +
        c15 * (η * H ^ 3 * (ν + H) * ι * S * A * K + H ^ 4 * S ^ 2 * A * β * ι) →
      R ≤ c * (1 + Real.log (S * A * H * K / δ)) ^ 6 *
        (H ^ (5 / 2 : ℝ) * Real.sqrt (S * A * K) + H ^ 4 * S ^ 2 * A) := by
  have hlogC := one_le_logC C hC
  have hC0 : 0 < C := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 * (Real.log C + 1) := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by rw [hκ]; linarith
  obtain ⟨k1, hk1⟩ : ∃ k1 : ℝ, k1 = c9 + 10 * c10 + 1 + c11 := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k2 : ℝ, k2 = (1 + κ ^ 3) * C ^ 3 * (10 * κ ^ 2 + 1) * κ := ⟨_, rfl⟩
  obtain ⟨k3, hk3⟩ : ∃ k3 : ℝ, k3 = (1 + κ ^ 3) * (10 * κ ^ 2 + 1) * κ := ⟨_, rfl⟩
  have hk1p : 0 ≤ k1 := by rw [hk1]; linarith
  have hk2p : 0 ≤ k2 := by rw [hk2]; positivity
  have hk3p : 0 ≤ k3 := by rw [hk3]; positivity
  refine ⟨k1 * k2 + (k1 + 2 + c15) * Real.sqrt k3 + c11 + 3 * c15 * κ + 1, by positivity, ?_⟩
  intro S A H K δ ι ν η β R hS hA hH hHS hK hδ hδ1 hι hν hη hβ hR
  obtain ⟨Lg, hLg⟩ : ∃ Lg : ℝ, Lg = Real.log (S * A * H * K / δ) := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 1 + Lg := ⟨_, rfl⟩
  have hSAHK := one_le_mul4 S A H K hS hA hH hK
  have hX : 1 ≤ S * A * H * K / δ := by rw [le_div_iff₀ hδ]; linarith
  have hLg0 : 0 ≤ Lg := by rw [hLg]; exact Real.log_nonneg hX
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; linarith
  have hιeq : ι = 2 * Real.log C + 2 * Lg := by
    rw [hι, hLg]
    have : C * S * A * H * K / δ = C * (S * A * H * K / δ) := by ring
    rw [this, Real.log_mul (by linarith) (by positivity)]; ring
  obtain ⟨hι2, hιΛ'⟩ := iota_bounds (Real.log C) Lg ι hlogC hLg0 hιeq
  have hιΛ : ι ≤ κ * Λ := by rw [hκ, hΛ]; exact hιΛ'
  have hι0 : 0 < ι := by linarith
  obtain ⟨hβ0', hβΛ'⟩ := beta_bound S A H K δ hS hA hH hK hδ hδ1
  have hβΛ : β ≤ 3 * Λ := by rw [hβ, hΛ, hLg]; exact hβΛ'
  have hlogA0 : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlogA : Real.log A ≤ Λ := by rw [hΛ, hLg]; exact logA_bound S A H K δ hS hA hH hK hδ hδ1
  have hν0 : 0 ≤ ν := by rw [hν]; positivity
  have hνH : 0 < ν + H := by linarith
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℝ, N0 = H * Real.log A + ι ^ 3 := ⟨_, rfl⟩
  obtain ⟨D0, hD0⟩ : ∃ D0 : ℝ, D0 = H ^ 3 * (ν + H) * ι * S * A * K := ⟨_, rfl⟩
  have hN0p : 0 < N0 := by rw [hN0]; positivity
  have hD0p : 0 < D0 := by rw [hD0]; have : 0 < S := by linarith
                           have : 0 < A := by linarith
                           have : 0 < K := by linarith
                           positivity
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / (C ^ 3 * H ^ 2 * (ν + H) * (ι + 0)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.sqrt (N0 / D0) := ⟨_, rfl⟩
  have hxp : 0 < x := by rw [hx]; have : 0 < H := by linarith
                         positivity
  have hyp : 0 < y := by rw [hy]; positivity
  have hη' : η = min x y := by rw [hη, hx, hy, hN0, hD0]
  have hηp : 0 < η := by rw [hη']; exact lt_min hxp hyp
  have hηy : η ≤ y := by rw [hη']; exact min_le_right _ _
  have hinv : 1 / η ≤ 1 / x + 1 / y := by rw [hη']; exact inv_min_le x y hxp hyp
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = Real.sqrt (N0 * D0) := ⟨_, rfl⟩
  obtain ⟨hNy, hyD⟩ := sqrt_ids N0 D0 hN0p hD0p
  rw [← hy, ← hQ] at hNy hyD
  have hH5 : H ^ 5 * K ≤ D0 := by rw [hD0]; exact H5_le H S A K ν ι hH hHS hA hK hν0 (by linarith)
  have hR1 := collect c9 c10 c11 c15 ι ν η x y H S A K (Real.log A) β R N0 D0 Q h9 h10 h11 h15
    (by linarith) hν hlogA0 hH hηp hηy hinv hN0 hD0 hH5 hyD hNy hD0p.le (by linarith) hR
  rw [← hk1] at hR1
  obtain ⟨hN0Λ', hνHΛ⟩ := lam_bounds H (Real.log A) ι ν κ Λ hH hlogA hlogA0 hι0.le hιΛ hκ1 hΛ1 hν
  have hN0Λ : N0 ≤ (1 + κ ^ 3) * H * Λ ^ 3 := by rw [hN0]; exact hN0Λ'
  have hS2A : 1 ≤ S ^ 2 * A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hS) hA
  have hH4 : 0 ≤ H ^ 4 := by positivity
  have hT1 : N0 / x ≤ k2 * Λ ^ 6 * (H ^ 4 * S ^ 2 * A) := by
    have hN0x : N0 / x = N0 * (C ^ 3 * H ^ 2 * (ν + H) * ι) := by rw [hx]; field_simp; ring
    rw [hN0x]
    have hCH : 0 ≤ C ^ 3 * H ^ 2 := by positivity
    calc N0 * (C ^ 3 * H ^ 2 * (ν + H) * ι)
        ≤ ((1 + κ ^ 3) * H * Λ ^ 3) * (C ^ 3 * H ^ 2 * ((10 * κ ^ 2 + 1) * H * Λ ^ 2) * (κ * Λ)) := by
          apply mul_le_mul hN0Λ _ (by positivity) (by positivity)
          apply mul_le_mul _ hιΛ hι0.le (by positivity)
          exact mul_le_mul_of_nonneg_left hνHΛ hCH
      _ = k2 * Λ ^ 6 * H ^ 4 := by rw [hk2]; ring
      _ ≤ k2 * Λ ^ 6 * (H ^ 4 * S ^ 2 * A) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc H ^ 4 = H ^ 4 * 1 := by ring
            _ ≤ H ^ 4 * (S ^ 2 * A) := mul_le_mul_of_nonneg_left hS2A hH4
            _ = H ^ 4 * S ^ 2 * A := by ring
  have hSAK : 0 ≤ S * A * K := by positivity
  have hND : N0 * D0 ≤ k3 * Λ ^ 6 * H ^ 5 * (S * A * K) := by
    calc N0 * D0 = N0 * (H ^ 3 * (ν + H) * ι * (S * A * K)) := by rw [hD0]; ring
      _ ≤ ((1 + κ ^ 3) * H * Λ ^ 3) * (H ^ 3 * ((10 * κ ^ 2 + 1) * H * Λ ^ 2) * (κ * Λ) * (S * A * K)) := by
          apply mul_le_mul hN0Λ _ (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_right _ hSAK
          apply mul_le_mul _ hιΛ hι0.le (by positivity)
          exact mul_le_mul_of_nonneg_left hνHΛ (by positivity)
      _ = k3 * Λ ^ 6 * H ^ 5 * (S * A * K) := by rw [hk3]; ring
  have hQΛ : Q ≤ Real.sqrt k3 * Λ ^ 6 * (H ^ (5 / 2 : ℝ) * Real.sqrt (S * A * K)) := by
    rw [hQ]; exact sqrt_bound k3 Λ H S A K N0 D0 hk3p hΛ1 hH hSAK hN0p.le hD0p.le hND
  have hT5 : c15 * (H ^ 4 * S ^ 2 * A * β * ι) ≤ 3 * c15 * κ * Λ ^ 6 * (H ^ 4 * S ^ 2 * A) := by
    have hβι : β * ι ≤ 3 * κ * Λ ^ 6 := by
      have h1 : β * ι ≤ (3 * Λ) * (κ * Λ) := mul_le_mul hβΛ hιΛ hι0.le (by positivity)
      have h2 : Λ ^ 2 ≤ Λ ^ 6 := pow_le_pow_right₀ hΛ1 (by norm_num)
      have h3 : (3 * Λ) * (κ * Λ) = 3 * κ * Λ ^ 2 := by ring
      have h4 : 3 * κ * Λ ^ 2 ≤ 3 * κ * Λ ^ 6 := mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    have : 0 ≤ c15 * (H ^ 4 * S ^ 2 * A) := by positivity
    calc c15 * (H ^ 4 * S ^ 2 * A * β * ι) = c15 * (H ^ 4 * S ^ 2 * A) * (β * ι) := by ring
      _ ≤ c15 * (H ^ 4 * S ^ 2 * A) * (3 * κ * Λ ^ 6) := mul_le_mul_of_nonneg_left hβι this
      _ = 3 * c15 * κ * Λ ^ 6 * (H ^ 4 * S ^ 2 * A) := by ring
  have hT3 : c11 * H ≤ c11 * Λ ^ 6 * (H ^ 4 * S ^ 2 * A) := by
    have h1 : 1 ≤ Λ ^ 6 := one_le_pow₀ hΛ1
    have h2 : H ≤ H ^ 4 := le_self_pow₀ hH (by norm_num)
    have h4 : H ^ 4 ≤ H ^ 4 * S ^ 2 * A := by
      calc H ^ 4 = H ^ 4 * 1 := by ring
        _ ≤ H ^ 4 * (S ^ 2 * A) := mul_le_mul_of_nonneg_left hS2A hH4
        _ = H ^ 4 * S ^ 2 * A := by ring
    have h5 : H ^ 4 * S ^ 2 * A ≤ Λ ^ 6 * (H ^ 4 * S ^ 2 * A) :=
      le_mul_of_one_le_left (by positivity) h1
    have : H ≤ Λ ^ 6 * (H ^ 4 * S ^ 2 * A) := by linarith
    calc c11 * H ≤ c11 * (Λ ^ 6 * (H ^ 4 * S ^ 2 * A)) := mul_le_mul_of_nonneg_left this h11
      _ = _ := by ring
  have hfin := final_combine k1 k2 (Real.sqrt k3) c11 c15 κ Λ
    (H ^ (5 / 2 : ℝ) * Real.sqrt (S * A * K)) (H ^ 4 * S ^ 2 * A) Q (N0 / x) (H ^ 4 * S ^ 2 * A * β * ι) H
    hk1p hk2p (Real.sqrt_nonneg _) h11 h15 (by linarith) (by positivity) (by positivity) (by positivity)
    hT1 hQΛ hT3 hT5 R hR1
  rw [hΛ, hLg] at hfin
  exact hfin

end IntroDelayAMDP.MainAux

open IntroDelayAMDP IntroDelayAMDP.MainAux MeasureTheory

theorem solution :
    ∃ C₀ : ℝ, ∀ C ≥ C₀, ∃ c > (0 : ℝ), ∃ q : ℕ,
      ∀ (St A : Type) [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] (H K : ℕ)
      (L : LayeredSpace St H) (P : St → A → St → ℝ), IsTransition L P →
      ∀ ℓ : ℕ → St → A → ℝ, (∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → 1 ≤ K →
      tapeMeasure St A K H {ω | ∃ π : St → A → ℝ, IsPolicy π ∧
          c * (1 + Real.log ((Fintype.card St : ℝ) * (Fintype.card A : ℝ) * H * K / δ)) ^ q *
              ((H : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt ((Fintype.card St : ℝ) * (Fintype.card A : ℝ) * K) +
                (H : ℝ) ^ 4 * (Fintype.card St : ℝ) ^ 2 * (Fintype.card A : ℝ)) <
            regret L P ℓ
              (alg1Policy L P ℓ (tabParams C 0 (Fintype.card St) (Fintype.card A) H K δ) ω) π K}
        ≤ ENNReal.ofReal δ := by
  obtain ⟨C9, hC9⟩ := lemma_A_9
  obtain ⟨C10, hC10⟩ := lemma_A_10
  obtain ⟨C11, hC11⟩ := lemma_A_11
  obtain ⟨C7, hC7⟩ := lemma_A_7
  obtain ⟨C14, hC14⟩ := lemma_A_14
  obtain ⟨C15, hC15⟩ := lemma_A_15
  refine ⟨max (max (max C9 C10) (max C11 C7)) (max (max C14 C15) 100), fun C hC => ?_⟩
  have h9C : C ≥ C9 := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hC
  have h10C : C ≥ C10 := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hC
  have h11C : C ≥ C11 := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hC
  have h7C : C ≥ C7 := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hC
  have h14C : C ≥ C14 := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hC
  have h15C : C ≥ C15 := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hC
  have h100 : 100 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC
  obtain ⟨c9, hc9pos, hc9⟩ := hC9 C h9C
  obtain ⟨c10, hc10pos, hc10⟩ := hC10 C h10C
  obtain ⟨c11, hc11pos, hc11⟩ := hC11 C h11C
  obtain ⟨c15, hc15pos, hc15⟩ := hC15 C h15C
  obtain ⟨c, hcpos, hc⟩ := arith_core C h100 c9 c10 c11 c15 hc9pos.le hc10pos.le hc11pos.le hc15pos.le
  refine ⟨c, hcpos, 6, ?_⟩
  intro St A _ _ _ _ H K L P hP ℓ hℓ δ hδ hδ1 hK
  obtain ⟨πs, hπs, hopt⟩ := regret_le_opt L P hP ℓ K
  have h1 := lemma_A_1 St A H K L P hP ℓ hℓ δ hδ hδ1 hK C
  have h7 := hC7 C h7C St A H K L P hP ℓ hℓ δ hδ hδ1 hK
  have h14 := hC14 C h14C St A H K L P hP ℓ hℓ δ hδ hδ1 hK
  have h9 := hc9 St A H K L P hP ℓ hℓ δ hδ hδ1 hK πs hπs
  have h10 := hc10 St A H K L P hP ℓ hℓ δ hδ hδ1 hK πs hπs
  have h11 := hc11 St A H K L P hP ℓ hℓ δ hδ hδ1 hK πs hπs
  have h15 := hc15 St A H K L P hP ℓ hℓ δ hδ hδ1 hK πs hπs
  set p := tabParams C 0 (Fintype.card St) (Fintype.card A) H K δ with hp
  obtain ⟨_, hG, hcov⟩ := h1
  set μ := tapeMeasure St A K H with hμ
  set G := goodEvent K L P ℓ p (K - 1) with hGdef
  set Cv := coverEvent K L P ℓ p (K - 1) with hCvdef
  set E7 := eventA7 K L P ℓ p with hE7def
  set E14 := eventA14 K L P ℓ p with hE14def
  set S : ℝ := (Fintype.card St : ℝ) with hS
  set Aa : ℝ := (Fintype.card A : ℝ) with hAa
  -- basic facts
  have hS1 : (1 : ℝ) ≤ S := by
    rw [hS]; exact_mod_cast Fintype.card_pos_iff.2 ⟨L.s0⟩
  have hA1 : (1 : ℝ) ≤ Aa := by rw [hAa]; exact_mod_cast Fintype.card_pos
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by
    have := L.layer_lt L.s0; exact_mod_cast (by omega : 1 ≤ H)
  have hHS : (H : ℝ) ≤ S := by rw [hS]; exact_mod_cast card_ge_H L P hP
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hι : p.iota = 2 * Real.log (C * S * Aa * H * K / δ) := by simp [hp, tabParams, hS, hAa]
  have hν : p.nu = 10 * p.iota ^ 2 := by simp [hp, tabParams]
  have hη : p.eta = min (1 / (C ^ 3 * (H : ℝ) ^ 2 * (p.nu + H) * (p.iota + 0)))
      (Real.sqrt (((H : ℝ) * Real.log Aa + p.iota ^ 3) / ((H : ℝ) ^ 3 * (p.nu + H) * p.iota * S * Aa * K))) := by
    simp [hp, tabParams, hS, hAa]
  have hβ : p.beta = Real.log (16 * S ^ 2 * Aa * K / δ) := by simp [hp, tabParams, hS, hAa]
  -- the bad event is inside a union of failure events
  have hsub : {ω | ∃ π : St → A → ℝ, IsPolicy π ∧
          c * (1 + Real.log (S * Aa * H * K / δ)) ^ 6 *
              ((H : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt (S * Aa * K) + (H : ℝ) ^ 4 * S ^ 2 * Aa) <
            regret L P ℓ (alg1Policy L P ℓ p ω) π K} ⊆
      ((((((Gᶜ ∪ Cvᶜ) ∪ E7ᶜ) ∪ E14ᶜ) ∪
        (G ∩ E7 ∩ {ω | ∑ k ∈ Finset.range K, ∑ s, occS L P πs s *
            (bonus2 p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s +
              1 / 2 * bonus1 p.c1 p.eta p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s)
            + c9 * p.iota / p.eta < bias1 L P ℓ p ω πs})) ∪
        {ω | c10 * p.nu * p.iota / p.eta < bias2 L P ℓ p ω πs}) ∪
        (G ∩ {ω | (H : ℝ) * Real.log (Fintype.card A) / p.eta + 2 * p.eta * (H : ℝ) ^ 5 * K +
            1 / 2 * ∑ k ∈ Finset.range K, ∑ s, occS L P πs s *
              bonus1 p.c1 p.eta p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s +
            c11 * (1 / p.eta + H) < regTerm L P ℓ p ω πs})) := by
    intro ω hω
    obtain ⟨π, hπ, hbad⟩ := hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_or,
      not_not, not_and, not_lt] at hnot
    obtain ⟨⟨⟨⟨⟨⟨hGω, hCvω⟩, h7ω⟩, h14ω⟩, h9ω⟩, h10ω⟩, h11ω⟩ := hnot
    have b9 := h9ω ⟨hGω, h7ω⟩
    have b11 := h11ω hGω
    have b15 := h15 ω ⟨hCvω, h14ω⟩
    have hdec := regret_decomp L P hP ℓ p ω πs
    have hsplit : ∑ k ∈ Finset.range K, ∑ s, occS L P πs s * alg1Bonus L P ℓ p ω k s =
        ∑ k ∈ Finset.range K, ∑ s, occS L P πs s *
            (bonus2 p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s +
              1 / 2 * bonus1 p.c1 p.eta p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s) +
          1 / 2 * ∑ k ∈ Finset.range K, ∑ s, occS L P πs s *
              bonus1 p.c1 p.eta p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s := by
      simp only [alg1Bonus, bonus_split, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun s _ => ?_))
      ring
    have hR : regret L P ℓ (alg1Policy L P ℓ p ω) πs K ≤
        c9 * p.iota / p.eta + c10 * p.nu * p.iota / p.eta +
          ((H : ℝ) * Real.log Aa / p.eta + 2 * p.eta * (H : ℝ) ^ 5 * K + c11 * (1 / p.eta + H)) +
          c15 * (p.eta * (H : ℝ) ^ 3 * (p.nu + H) * p.iota * S * Aa * K +
            (H : ℝ) ^ 4 * S ^ 2 * Aa * p.beta * p.iota) := by
      rw [hdec]
      rw [hsplit] at b15
      linarith
    have hfin := hc S Aa H K δ p.iota p.nu p.eta p.beta _ hS1 hA1 hH1 hHS hK1 hδ hδ1 hι hν hη hβ hR
    have := hopt (alg1Policy L P ℓ p ω) π hπ
    linarith
  have hμ1 : μ (Gᶜ) ≤ ENNReal.ofReal (δ / 4) := hG
  calc μ {ω | ∃ π : St → A → ℝ, IsPolicy π ∧
          c * (1 + Real.log (S * Aa * H * K / δ)) ^ 6 *
              ((H : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt (S * Aa * K) + (H : ℝ) ^ 4 * S ^ 2 * Aa) <
            regret L P ℓ (alg1Policy L P ℓ p ω) π K}
      ≤ _ := measure_mono hsub
    _ ≤ ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 8) +
          ENNReal.ofReal (δ / 32) + ENNReal.ofReal (3 * δ / 32) + ENNReal.ofReal (δ / 16) +
          ENNReal.ofReal (δ / 16) := by
        refine le_trans (measure_union_le _ _) (add_le_add ?_ h11)
        refine le_trans (measure_union_le _ _) (add_le_add ?_ h10)
        refine le_trans (measure_union_le _ _) (add_le_add ?_ h9)
        refine le_trans (measure_union_le _ _) (add_le_add ?_ h14)
        refine le_trans (measure_union_le _ _) (add_le_add ?_ h7)
        exact le_trans (measure_union_le _ _) (add_le_add hG hcov)
    _ = ENNReal.ofReal (δ / 4 + δ / 4 + δ / 8 + δ / 32 + 3 * δ / 32 + δ / 16 + δ / 16) := by
        rw [ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add,
          ENNReal.ofReal_add, ENNReal.ofReal_add] <;> positivity
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (by linarith)
