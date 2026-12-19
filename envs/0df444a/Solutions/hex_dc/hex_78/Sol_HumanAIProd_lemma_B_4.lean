-- Prove2me | solution 1 for HumanAIProd.lemma_B_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:56:54.121436+00:00
-- url     : https://prove2.me/submissions/d9cea1a5-cf54-4a38-b484-e273dffc7fc7

import Mathlib
import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

open HumanAIProd Set Filter

private lemma sorted {N : ℕ} {s : ℕ → ℝ} (hs : ∀ i, 1 ≤ i → i < N → s i ≤ s (i+1))
    {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hk : k ≤ N) : s i ≤ s k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (ih (by omega)).trans (hs k (by omega) (by omega))

private lemma positiveSlope {f : ℝ → ℝ} {u : ℝ} (hc : ConcaveOn ℝ (Ici u) f)
    (hm : StrictMonoOn f (Ici u)) (hd : Differentiable ℝ f) (x : ℝ) (hx : u ≤ x) :
    0 < deriv f x := by
  have hy : x < x+1 := by linarith
  have h := hc.slope_le_deriv hx (hx.trans hy.le) hy (hd x)
  rw [slope_def_field] at h
  exact (div_pos (sub_pos.2 (hm hx (hx.trans hy.le) hy)) (sub_pos.2 hy)).trans_le h

private lemma productCross {x y : ℕ → ℝ} {S T : Finset ℕ} (hs : S ⊆ T)
    (h : ∀ i ∈ T, 0 ≤ y i ∧ y i ≤ x i) :
    (∏ i ∈ S, x i) * (∏ j ∈ T, y j) ≤ (∏ i ∈ S, y i) * (∏ j ∈ T, x j) := by
  have px := Finset.prod_nonneg (s := S) (f := x) fun i hi => (h i (hs hi)).1.trans (h i (hs hi)).2
  have py := Finset.prod_nonneg (s := S) (f := y) fun i hi => (h i (hs hi)).1
  have hle : (∏ i ∈ T \ S, y i) ≤ ∏ i ∈ T \ S, x i :=
    Finset.prod_le_prod (fun i hi => (h i (Finset.mem_sdiff.mp hi).1).1)
      (fun i hi => (h i (Finset.mem_sdiff.mp hi).1).2)
  rw [← Finset.prod_sdiff hs, ← Finset.prod_sdiff hs]
  linarith only [mul_le_mul_of_nonneg_left hle (mul_nonneg px py)]

private lemma avg {I : Finset ℕ} {X Y U V : ℕ → ℝ} {C : ℝ} (hc : 0 < C) (hn : I.Nonempty)
    (hp : ∀ i ∈ I, 0 < X i ∧ X i ≤ Y i ∧ 0 < U i ∧ U i < V i)
    (hq : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → X i * Y j ≤ Y i * X j ∧ U j ≤ U i) :
    (∑ i ∈ I, X i * U i) / ((∑ i ∈ I, X i) + C) <
    (∑ i ∈ I, Y i * V i) / ((∑ i ∈ I, Y i) + C) := by
  have hx := Finset.sum_pos (fun i hi => (hp i hi).1) hn
  have hy := Finset.sum_pos (fun i hi => (hp i hi).1.trans_le (hp i hi).2.1) hn
  have hs : ∑ i ∈ I, X i * U i ≤ ∑ i ∈ I, Y i * U i := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (hp i hi).2.1 (hp i hi).2.2.1.le
  have hxy : (∑ i ∈ I, X i * U i) * (∑ j ∈ I, Y j) + (∑ i ∈ I, Y i) * (∑ j ∈ I, X j * U j) ≤
      (∑ i ∈ I, Y i * U i) * (∑ j ∈ I, X j) + (∑ i ∈ I, X i) * (∑ j ∈ I, Y j * U j) := by
    simp only [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    rcases le_total i j with h|h
    · obtain ⟨a,b⟩ := hq i hi j hj h
      linarith only [mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b)]
    · obtain ⟨a,b⟩ := hq j hj i hi h
      linarith only [mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b)]
  have ht : ∑ i ∈ I, Y i * U i < ∑ i ∈ I, Y i * V i := by
    apply Finset.sum_lt_sum_of_nonempty hn
    intro i hi
    exact mul_lt_mul_of_pos_left (hp i hi).2.2.2 ((hp i hi).1.trans_le (hp i hi).2.1)
  apply (div_lt_div_iff₀ (add_pos hx hc) (add_pos hy hc)).2
  linarith only [hxy, mul_le_mul_of_nonneg_right hs hc.le, mul_lt_mul_of_pos_right ht (add_pos hx hc)]

theorem solution (p b w1 w2 lam : ℝ → ℝ) (γ μ : ℝ) (N : ℕ) (s : ℕ → ℝ) (hγ : 0 < γ)
    (hp : IsProductionFn p γ) (hh : IsInteraction (fun s a => b s + w1 s * w2 a))
    (hb : IsFactor b) (hw1 : IsFactor w1) (hw2 : IsFactor w2)
    (hlam : IsTransition lam) (hμ : 0 < μ) (hS : IsSkillSet N s)
    (m : ℕ) (hm1 : 1 ≤ m) (hmN : m < N) :
    StrictMonoOn (Hfun (fun s a => b s + w1 s * w2 a) w1 lam (xstar p γ) μ N s m)
      (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m) := by
  intro a ha d hd had
  let h := fun t z => b t + w1 t * w2 z
  let X := xstar p γ
  let I := Finset.Icc 1 m
  let e := fun z i => X - h (s i) z
  let r := fun z i => lam (e z i)
  let U := fun z i => deriv lam (e z i) * w1 (s i) / r z i
  let W := fun z i => Acoef h lam X s i m z / μ ^ (i-1)
  let C := ∑ k ∈ Finset.Icc (m+1) N, Bcoef lam k m / μ ^ (k-1)
  have hC : 0 < C := by
    apply Finset.sum_pos _ ⟨m+1,Finset.mem_Icc.mpr ⟨le_rfl,hmN⟩⟩
    intro i hi
    unfold Bcoef
    exact div_pos (pow_pos (hlam.pos 0 le_rfl) _) (pow_pos hμ _)
  simp only [Imid,if_neg (by omega : m ≠ 0),if_neg hmN.ne,mem_setOf_eq] at ha hd
  have hs (i : ℕ) (hi : i ∈ I) : 0 ≤ s i := hS.2.1.trans
    (sorted (fun j h1 h2 => (hS.2.2 j h1 h2).le) le_rfl (Finset.mem_Icc.mp hi).1
      ((Finset.mem_Icc.mp hi).2.trans hmN.le))
  have he (i : ℕ) (hi : i ∈ I) : 0 ≤ e d i ∧ e d i < e a i := by
    have hm := sorted (fun j h1 h2 => (hS.2.2 j h1 h2).le) (Finset.mem_Icc.mp hi).1
      (Finset.mem_Icc.mp hi).2 hmN.le
    have hm0 := (hs i hi).trans hm
    exact ⟨sub_nonneg.2 (((hh.mono_s _ hd.1).monotoneOn (hs i hi) hm0 hm).trans hd.2.1.le),
      sub_lt_sub_left (hh.mono_a _ (hs i hi) ha.1 hd.1 had) _⟩
  have hr (i : ℕ) (hi : i ∈ I) : 0 < r d i ∧ r d i < r a i := by
    obtain ⟨h0,h1⟩ := he i hi
    exact ⟨hlam.pos _ h0,hlam.mono h0 (h0.trans h1.le) h1⟩
  have hU (i : ℕ) (hi : i ∈ I) : 0 < U a i ∧ U a i < U d i := by
    obtain ⟨h0,h1⟩ := he i hi
    obtain ⟨h2,h3⟩ := hr i hi
    have hw : 0 < w1 (s i) := by
      apply lt_of_le_of_ne (hw1.nonneg _ (hs i hi))
      intro hz
      have ht := hh.mono_a _ (hs i hi) ha.1 hd.1 had
      simp [← hz] at ht
    have h4 := positiveSlope hlam.concave hlam.mono hlam.diff _ (h0.trans h1.le)
    have h5 := hlam.concave.antitoneOn_deriv (fun t _ => hlam.diff t) h0 (h0.trans h1.le) h1.le
    refine ⟨div_pos (mul_pos h4 hw) (h2.trans h3), ?_⟩
    apply (div_lt_div_iff₀ (h2.trans h3) h2).2
    exact (mul_lt_mul_of_pos_left h3 (mul_pos h4 hw)).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 hw.le) (h2.trans h3).le)
  have incl (i : ℕ) (hi : i ∈ I) : Finset.Icc i m ⊆ I := fun j hj =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2⟩
  let R := fun z i => ∏ j ∈ Finset.Icc i m, r z j
  have hR (i : ℕ) (hi : i ∈ I) : 0 < R d i ∧ R d i ≤ R a i := by
    have h0 (j : ℕ) (hj : j ∈ Finset.Icc i m) := hr j (incl i hi hj)
    exact ⟨Finset.prod_pos (fun j hj => (h0 j hj).1),
      Finset.prod_le_prod (fun j hj => (h0 j hj).1.le) (fun j hj => (h0 j hj).2.le)⟩
  let S := fun z i => ∑ j ∈ Finset.Icc i m, U z j
  change (∑ i ∈ I, W a i * S a i) / ((∑ i ∈ I, W a i) + C) <
    (∑ i ∈ I, W d i * S d i) / ((∑ i ∈ I, W d i) + C)
  apply avg hC ⟨m,Finset.mem_Icc.mpr ⟨hm1,le_rfl⟩⟩
  · intro i hi
    obtain ⟨h0,h1⟩ := hR i hi
    have hn : (Finset.Icc i m).Nonempty := ⟨i,Finset.mem_Icc.mpr ⟨le_rfl,(Finset.mem_Icc.mp hi).2⟩⟩
    exact ⟨div_pos (one_div_pos.2 (h0.trans_le h1)) (pow_pos hμ _),
      div_le_div_of_nonneg_right (one_div_le_one_div_of_le h0 h1) (pow_pos hμ _).le,
      Finset.sum_pos (fun j hj => (hU j (incl i hi hj)).1) hn,
      Finset.sum_lt_sum_of_nonempty hn (fun j hj => (hU j (incl i hi hj)).2)⟩
  · intro i hi j hj hij
    have sub : Finset.Icc j m ⊆ Finset.Icc i m := fun k hk =>
      Finset.mem_Icc.mpr ⟨hij.trans (Finset.mem_Icc.mp hk).1,(Finset.mem_Icc.mp hk).2⟩
    refine ⟨?_,Finset.sum_le_sum_of_subset_of_nonneg sub (fun k hk _ => (hU k (incl i hi hk)).1.le)⟩
    have hprod : R a j * R d i ≤ R d j * R a i := productCross sub
      (fun k hk => ⟨(hr k (incl i hi hk)).1.le,(hr k (incl i hi hk)).2.le⟩)
    obtain ⟨h0,h1⟩ := hR i hi
    obtain ⟨h2,h3⟩ := hR j hj
    have h4 := h0.trans_le h1
    have h5 := h2.trans_le h3
    change 1 / R a i / μ^(i-1) * (1 / R d j / μ^(j-1)) ≤
      1 / R d i / μ^(i-1) * (1 / R a j / μ^(j-1))
    field_simp
    linarith only [hprod]
