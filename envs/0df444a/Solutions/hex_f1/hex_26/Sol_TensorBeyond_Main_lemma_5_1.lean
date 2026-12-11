-- Prove2me | solution 1 for TensorBeyond.Main.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:43:13.564522+00:00
-- url     : https://prove2.me/submissions/63afca6c-b9a3-470f-bcf4-dc84b8c8cf7e

import Definitions.hex_ab.hex_30.Def_TensorBeyond_Main_Model

set_option autoImplicit false

open TensorBeyond.Main
open Filter Topology

namespace TensorBeyondPairwise

private noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

private lemma average_prod {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (f : ι → α → ℝ) :
    average (fun x : ι → α => ∏ i, f i (x i)) = ∏ i, average (f i) := by
  classical
  unfold average
  rw [Finset.prod_div_distrib, Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod]

private lemma average_eval {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (i : ι) (g : α → ℝ) : average (fun x : ι → α => g (x i)) = average g := by
  classical
  have h (x : ι → α) : (∏ k, if k = i then g (x k) else 1) = g (x i) := by
    rw [Finset.prod_ite_eq', if_pos (Finset.mem_univ _)]
  simp_rw [← h]
  rw [average_prod (fun k z => if k = i then g z else 1)]
  have hfactor (k : ι) : average (fun z => if k = i then g z else 1) =
      if k = i then average g else 1 := by
    by_cases hk : k = i
    · simp [hk]
    · have hcard : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp [average, hk, hcard]
  simp_rw [hfactor]
  rw [Finset.prod_ite_eq', if_pos (Finset.mem_univ _)]

private def sign (u : ℤˣ) : ℝ := ((u : ℤ) : ℝ)

private lemma sign_sq (u : ℤˣ) : sign u ^ 2 = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [sign]

private lemma sign_average (t : ℝ) :
    average (fun u => Real.exp (t * sign u)) = Real.cosh t := by
  have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u
    simp
  unfold average
  rw [hu, Fintype.card_units_int, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [sign, Real.cosh_eq]

private def twist {n m : ℕ} (i j : Fin m) (hij : i ≠ j) : Sample n m ≃ Sample n m := by
  let f (v : Sample n m) (k : Fin m) (u : Fin n) :=
    if k = i then v i u * v j u else v k u
  have hf : Function.Involutive f := by
    intro v
    funext k u
    by_cases hk : k = i
    · subst k
      have hs : v j u * v j u = 1 := by
        rcases Int.units_eq_one_or (v j u) with hs | hs <;> simp [hs]
      simp [f, Ne.symm hij, mul_assoc, hs]
    · simp [f, hk]
  exact hf.toPerm f

private lemma pair_mgf {n m : ℕ} (i j : Fin m) (hij : i ≠ j) (t : ℝ) :
    average (fun v : Sample n m => Real.exp (t * dot (vec v i) (vec v j))) =
      Real.cosh t ^ n := by
  classical
  let g (x : Fin n → ℤˣ) := Real.exp (t * ∑ u, sign (x u))
  have htwist (v : Sample n m) : Real.exp (t * dot (vec v i) (vec v j)) =
      g (twist i j hij v i) := by
    simp [g, twist, Function.Involutive.toPerm, dot, vec, sign]
  simp_rw [htwist]
  have he := (twist (n := n) i j hij).sum_comp (fun v => g (v i))
  change (∑ v, g (twist i j hij v i)) / _ = _
  rw [he]
  change average (fun v : Sample n m => g (v i)) = _
  rw [average_eval]
  unfold g
  simp_rw [Finset.mul_sum, Real.exp_sum]
  rw [average_prod (fun (_ : Fin n) u => Real.exp (t * sign u))]
  simp [sign_average]

private lemma dot_eq_mul_ip {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) :
    dot x y = (n : ℝ) * ip x y := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [ip, dot, one_div, hn']

private lemma pair_tail {n m : ℕ} (hn : 0 < n) (i j : Fin m) (hij : i ≠ j)
    (σ : ℝ) (hσ : σ ^ 2 = 1) :
    probV n m (fun v => 1 / 20 < σ * ip (vec v i) (vec v j)) ≤
      Real.exp (-(n : ℝ) / 800) := by
  classical
  let bad := Finset.univ.filter (fun v : Sample n m => 1 / 20 < σ * ip (vec v i) (vec v j))
  let w (v : Sample n m) := Real.exp ((σ / 20) * dot (vec v i) (vec v j))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : (0 : ℝ) < Fintype.card (Sample n m) := by exact_mod_cast Fintype.card_pos
  have hthreshold (v : Sample n m) (hv : v ∈ bad) : Real.exp ((n : ℝ) / 400) ≤ w v := by
    have hb : 1 / 20 < σ * ip (vec v i) (vec v j) := (Finset.mem_filter.mp hv).2
    apply Real.exp_le_exp.mpr
    rw [dot_eq_mul_ip hn]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) hn'.le]
  have hsum : (bad.card : ℝ) * Real.exp ((n : ℝ) / 400) ≤ ∑ v, w v := by
    calc
      _ = ∑ _v ∈ bad, Real.exp ((n : ℝ) / 400) := by simp [nsmul_eq_mul]
      _ ≤ ∑ v ∈ bad, w v := Finset.sum_le_sum hthreshold
      _ ≤ ∑ v, w v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
        intro v _ _
        exact (Real.exp_pos _).le)
  have hmgf : average w ≤ Real.exp ((n : ℝ) / 800) := by
    unfold w
    rw [pair_mgf i j hij, show (n : ℝ) / 800 = (n : ℝ) * (1 / 800) by ring, Real.exp_nat_mul]
    gcongr
    have h : (σ / 20) ^ 2 / 2 = 1 / 800 := by nlinarith
    simpa only [h] using Real.cosh_le_exp_half_sq (σ / 20)
  change (bad.card : ℝ) / Fintype.card (Sample n m) ≤ _
  have hb : (bad.card : ℝ) / Fintype.card (Sample n m) ≤
      Real.exp ((n : ℝ) / 800) / Real.exp ((n : ℝ) / 400) := by
    apply (div_le_div_iff₀ hcard (Real.exp_pos _)).mpr
    exact hsum.trans ((div_le_iff₀ hcard).mp hmgf)
  rwa [← Real.exp_sub, show (n : ℝ) / 800 - (n : ℝ) / 400 = -(n : ℝ) / 800 by ring] at hb

private def pairwiseGood {n m : ℕ} (v : Sample n m) : Prop :=
  ∀ i j : Fin m, i ≠ j → |ip (vec v i) (vec v j)| ≤ 1 / 20

private lemma prob_pairwiseGood {n m : ℕ} (hn : 0 < n) :
    1 - 2 * (m : ℝ) ^ 2 * Real.exp (-(n : ℝ) / 800) ≤ probV n m pairwiseGood := by
  classical
  let bad (p : Fin m × Fin m) := Finset.univ.filter (fun v : Sample n m =>
    p.1 ≠ p.2 ∧ 1 / 20 < |ip (vec v p.1) (vec v p.2)|)
  let failed := Finset.univ.filter (fun v : Sample n m => ¬ pairwiseGood v)
  let total : ℝ := Fintype.card (Sample n m)
  have htotal : 0 < total := by
    dsimp [total]
    exact_mod_cast Fintype.card_pos
  have hbad (p : Fin m × Fin m) : ((bad p).card : ℝ) ≤
      2 * Real.exp (-(n : ℝ) / 800) * total := by
    by_cases hp : p.1 = p.2
    · simpa [bad, hp] using
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_pos _).le) htotal.le
    let upper := Finset.univ.filter (fun v : Sample n m => 1 / 20 < ip (vec v p.1) (vec v p.2))
    let lower := Finset.univ.filter (fun v : Sample n m => 1 / 20 < -ip (vec v p.1) (vec v p.2))
    have hsub : bad p ⊆ upper ∪ lower := by
      intro v hv
      have h := ((Finset.mem_filter.mp hv).2).2
      rcases lt_abs.mp h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hu : (upper.card : ℝ) ≤ Real.exp (-(n : ℝ) / 800) * total := by
      apply (div_le_iff₀ htotal).mp
      simpa [probV, upper, total] using pair_tail hn p.1 p.2 hp 1 (by norm_num)
    have hl : (lower.card : ℝ) ≤ Real.exp (-(n : ℝ) / 800) * total := by
      apply (div_le_iff₀ htotal).mp
      simpa [probV, lower, total] using pair_tail hn p.1 p.2 hp (-1) (by norm_num)
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le upper lower)
    exact (by exact_mod_cast h : (↑(bad p).card : ℝ) ≤ upper.card + lower.card).trans (by linarith)
  have hsub : failed ⊆ Finset.univ.biUnion bad := by
    intro v hv
    have h := (Finset.mem_filter.mp hv).2
    simp only [pairwiseGood, not_forall, not_le] at h
    obtain ⟨i, j, hij, h⟩ := h
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hij, h⟩⟩
  have hfail : (failed.card : ℝ) ≤ (2 * (m : ℝ) ^ 2 * Real.exp (-(n : ℝ) / 800)) * total := by
    calc
      _ ≤ ∑ p : Fin m × Fin m, ((bad p).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _p : Fin m × Fin m, 2 * Real.exp (-(n : ℝ) / 800) * total :=
        Finset.sum_le_sum (fun p _ => hbad p)
      _ = _ := by simp [nsmul_eq_mul, Fintype.card_prod, pow_two]; ring
  have hpartition : ((Finset.univ.filter (pairwiseGood (n := n) (m := m))).card : ℝ) + failed.card =
      total := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (pairwiseGood (n := n) (m := m))
    simpa [failed, total] using congrArg (fun k : ℕ => (k : ℝ)) h
  unfold probV
  change _ ≤ _ / total
  apply (le_div_iff₀ htotal).mpr
  linarith

private lemma ip_self_vec {n m : ℕ} (hn : 0 < n) (v : Sample n m) (i : Fin m) :
    ip (vec v i) (vec v i) = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h (u : Fin n) : vec v i u * vec v i u = 1 := by
    simpa [vec, sign, pow_two] using sign_sq (v i u)
  simp [ip, h, hn']

private lemma ip_cauchy_schwarz {n : ℕ} (x y : Fin n → ℝ) :
    ip x y ^ 2 ≤ ip x x * ip y y := by
  unfold ip
  simp only [← pow_two, mul_pow]
  linarith [mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y)
    (sq_nonneg (1 / (n : ℝ)))]

private lemma correlation_of_near {n : ℕ} {x y z : Fin n → ℝ} {δ : ℝ}
    (hx : ip x x ≤ 1) (hy : ip y y = 1) (hz : ip z z = 1)
    (hxy : 1 - δ ≤ |ip x y|) (hzy : |ip z y| ≤ 1 / 20) (hδ : δ ≤ 1 / 800) :
    ip z x ^ 2 ≤ 1 / 100 := by
  let σ : ℝ := if 0 ≤ ip x y then 1 else -1
  have hσ : |σ| = 1 := by dsimp [σ]; split <;> norm_num
  have hσsq : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have hsign : σ * ip x y = |ip x y| := by
    by_cases h : 0 ≤ ip x y
    · simp [σ, h, abs_of_nonneg h]
    · simp [σ, h, abs_of_neg (lt_of_not_ge h)]
  let d : Fin n → ℝ := fun u => x u - σ * y u
  have hd : ip d d = ip x x - 2 * (σ * ip x y) + σ ^ 2 * ip y y := by
    unfold ip
    have h : (∑ u, d u * d u) = ∑ u, (x u * x u - (2 * σ) * (x u * y u) + σ ^ 2 * (y u * y u)) := by
      apply Finset.sum_congr rfl
      intro u _
      dsimp [d]
      ring
    rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hsmall : ip d d ≤ (1 / 20 : ℝ) ^ 2 := by
    rw [hd, hsign, hσsq, hy]
    linarith
  have herr := (ip_cauchy_schwarz z d)
  rw [hz, one_mul] at herr
  have herr' : |ip z d| ≤ 1 / 20 := by
    exact abs_le_of_sq_le_sq (herr.trans hsmall) (by norm_num)
  have hdecomp : ip z x = ip z d + σ * ip z y := by
    unfold ip
    have h : (∑ u, z u * x u) = ∑ u, (z u * d u + σ * (z u * y u)) := by
      apply Finset.sum_congr rfl
      intro u _
      dsimp [d]
      ring
    rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have habs : |ip z x| ≤ 1 / 10 := by
    rw [hdecomp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hσ, one_mul]
    linarith
  calc
    ip z x ^ 2 = |ip z x| ^ 2 := (sq_abs _).symm
    _ ≤ (1 / 10 : ℝ) ^ 2 := by gcongr
    _ = 1 / 100 := by norm_num

private lemma eventually_bounds (a c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n ∧ (Real.log (n : ℝ)) ^ (-(1 : ℝ)) ≤ 1 / 800 ∧
      ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ a →
        2 * (m : ℝ) ^ 2 * Real.exp (-(n : ℝ) / 800) ≤ Real.log (n : ℝ) ^ (-c) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * a + c) (1 / 800) (by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hbig := (hlog.eventually_ge_atTop 800).and (hb.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hbig.and (eventually_ge_atTop (1 : ℕ)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨hlog, hb⟩, hn1⟩ := hN n hn
  change 800 ≤ Real.log (n : ℝ) at hlog
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  refine ⟨by omega, ?_, ?_⟩
  · rw [Real.rpow_neg_one]
    simpa only [one_div] using (inv_le_inv₀ hlogpos (by norm_num : (0 : ℝ) < 800)).mpr hlog
  intro m hm
  have hlog_le : Real.log (n : ℝ) ≤ n := (Real.log_le_sub_one_of_pos hnpos).trans (by linarith)
  have hpow := Real.rpow_le_rpow hlogpos.le hlog_le hc.le
  have hm2 : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * a) := by
    rw [mul_comm, Real.rpow_mul hnpos.le, Real.rpow_two]
    gcongr
  rw [Real.rpow_neg hlogpos.le, ← one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogpos c)).mpr
  calc
    _ ≤ 2 * (n : ℝ) ^ (2 * a + c) * Real.exp (-(n : ℝ) / 800) := by
      rw [Real.rpow_add hnpos]
      calc
        _ ≤ (2 * (n : ℝ) ^ (2 * a) * Real.exp (-(n : ℝ) / 800)) * (n : ℝ) ^ c := by gcongr
        _ = _ := by ring
    _ ≤ 1 := by
      dsimp only [Function.comp_apply] at hb
      rw [show -(1 / 800 : ℝ) * n = -(n : ℝ) / 800 by ring] at hb
      linarith

end TensorBeyondPairwise

open TensorBeyondPairwise in
theorem solution (a : ℝ) (_ha : 0 < a) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n m : ℕ, N₀ ≤ n → n ≤ m → (m : ℝ) ≤ (n : ℝ) ^ a →
      1 - Real.log (n : ℝ) ^ (-c) ≤ probV n m (fun v =>
        ∀ s : ℕ, s < m → ∀ vhat : Fin m → Fin n → ℝ,
          (∀ j : Fin m, (j : ℕ) < s →
            ip (vhat j) (vhat j) ≤ 1 ∧ 1 - Real.log (n : ℝ) ^ (-C) ≤ |ip (vhat j) (vec v j)|) →
          ∀ i j : Fin m, s ≤ (i : ℕ) → (j : ℕ) < s →
            ip (vec v i) (vhat j) ^ 2 ≤ (1 / 100 : ℝ)) := by
  classical
  obtain ⟨N, hN⟩ := eventually_bounds a c hc
  refine ⟨1, one_pos, N, fun n m hNn _ hm => ?_⟩
  obtain ⟨hn, hδ, hfail⟩ := hN n hNn
  refine (sub_le_sub_left (hfail m hm) 1).trans ((prob_pairwiseGood (m := m) hn).trans ?_)
  unfold probV
  gcongr
  rename_i v _
  intro hvGood s _ vhat hvhat i j hi hj
  have hij : i ≠ j := by
    intro h
    subst i
    omega
  exact correlation_of_near (hvhat j hj).1 (ip_self_vec hn v j) (ip_self_vec hn v i)
    (hvhat j hj).2 (hvGood i j hij) hδ
