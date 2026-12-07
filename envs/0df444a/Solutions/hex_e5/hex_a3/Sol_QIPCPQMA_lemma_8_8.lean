-- Prove2me | solution 1 for QIPCPQMA.lemma_8_8
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:52:46.061578+00:00
-- url     : https://prove2.me/submissions/a5e95da9-6b1f-43d1-b2dc-c4243fb372c8

import Definitions.hex_4c.hex_97.Def_QIPCPQMA_Extract

namespace Sol
open Matrix QIPCPQMA

lemma queries_le {m n N R : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (hR : ∀ i, hw (H i) ≤ R)
    (s : Fin N → Fin m) : (rowTesterQueries H s).card ≤ N * R := by
  classical
  have hsub : rowTesterQueries H s ⊆
      (Finset.univ : Finset (Fin N)).biUnion (fun j => Finset.univ.filter fun i => H (s j) i ≠ 0) := by
    intro i hi
    unfold rowTesterQueries at hi
    obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hi).2
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ j : Fin N, (Finset.univ.filter fun i => H (s j) i ≠ 0).card
      ≤ ∑ _j : Fin N, R := Finset.sum_le_sum (fun j _ => by
        have := hR (s j); unfold hw at this; convert this)
    _ = N * R := by simp

lemma rej_eq {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (N : ℕ) (x : F2Vec n) :
    rowTesterRejProb H N x = ((m : ℝ) ^ N - ((m : ℝ) - hw (H *ᵥ x)) ^ N) / (m : ℝ) ^ N := by
  classical
  unfold rowTesterRejProb
  congr 1
  set Z : Finset (Fin m) := Finset.univ.filter fun i => (H *ᵥ x) i = 0 with hZ
  have hcompl : (Finset.univ.filter fun s : Fin N → Fin m => ∃ j, (H *ᵥ x) (s j) ≠ 0)
      = (Fintype.piFinset fun _ : Fin N => Z)ᶜ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Fintype.mem_piFinset, hZ, not_forall]
  have hZc : (Z.card : ℝ) = (m : ℝ) - hw (H *ᵥ x) := by
    have h1 : Z.card + hw (H *ᵥ x) = m := by
      unfold hw
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (fun i => (H *ᵥ x) i = 0)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      rw [hZ]; convert this
    have : (Z.card : ℝ) + hw (H *ᵥ x) = m := by exact_mod_cast h1
    linarith
  have hle : (Fintype.piFinset fun _ : Fin N => Z).card ≤ Fintype.card (Fin N → Fin m) :=
    Finset.card_le_univ _
  rw [hcompl, Finset.card_compl, Nat.cast_sub hle, Fintype.card_piFinset_const, Fintype.card_fun]
  simp only [Fintype.card_fin]
  push_cast
  rw [hZc]

lemma hw_le {m : ℕ} (y : F2Vec m) : hw y ≤ m := by
  unfold hw
  exact (Finset.card_le_univ _).trans (by simp)

/-- core bound: with `t = ρ d / n`, `1 - (1 - t)^N ≤ rej`. -/
lemma rej_ge {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (ρ : ℝ) (hρ : 0 < ρ)
    (hltc : IsLTC H ρ) (N : ℕ) (x : F2Vec n) :
    0 ≤ ρ * (distCode H x : ℝ) / n ∧ ρ * (distCode H x : ℝ) / n ≤ 1 ∧
    1 - (1 - ρ * (distCode H x : ℝ) / n) ^ N ≤ rowTesterRejProb H N x := by
  have h0 : 0 ≤ ρ * (distCode H x : ℝ) / n := by positivity
  have hl := hltc x
  have hh : (hw (H *ᵥ x) : ℝ) ≤ m := by exact_mod_cast hw_le _
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp only [Nat.cast_zero, div_zero] at hl
    have ht : ρ * (distCode H x : ℝ) / n = 0 := le_antisymm hl h0
    rw [ht]
    refine ⟨le_refl _, by norm_num, ?_⟩
    simp only [sub_zero, one_pow, sub_self]
    unfold rowTesterRejProb; positivity
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 : (hw (H *ᵥ x) : ℝ) / m ≤ 1 := (div_le_one hm').2 hh
    refine ⟨h0, hl.trans h1, ?_⟩
    rw [rej_eq, sub_div, div_self (by positivity), ← div_pow, sub_div, div_self hm'.ne']
    have : (1 - (hw (H *ᵥ x) : ℝ) / m) ^ N ≤ (1 - ρ * (distCode H x : ℝ) / n) ^ N :=
      pow_le_pow_left₀ (by linarith) (by linarith) N
    linarith

lemma chord (L y : ℝ) (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) :
    y / L * (1 - Real.exp (-L)) ≤ 1 - Real.exp (-y) := by
  have hs0 : 0 ≤ y / L := by positivity
  have hs1 : y / L ≤ 1 := (div_le_one hL).2 hyL
  have hc := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-L)) (sub_nonneg.2 hs1) hs0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  have : y / L * -L = -y := by field_simp
  rw [this] at hc
  nlinarith

theorem main {m n R : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (ρ κ : ℝ) (hρ : 0 < ρ)
    (hltc : IsLTC H ρ) (hR : ∀ i, hw (H i) ≤ R) (hκ : ρ < κ) :
    (∀ N : ℕ, (∀ s : Fin N → Fin m, (rowTesterQueries H s).card ≤ N * R) ∧
      ∀ x : F2Vec n, 1 - (1 - ρ * (distCode H x : ℝ) / n) ^ N ≤ rowTesterRejProb H N x) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      (∀ s : Fin (amplifiedSamples κ ρ ε) → Fin m,
          (rowTesterQueries H s).card ≤ amplifiedSamples κ ρ ε * R) ∧
      ∀ x : F2Vec n, min (κ * (distCode H x : ℝ) / n) (1 - ε) ≤
        rowTesterRejProb H (amplifiedSamples κ ρ ε) x) := by
  refine ⟨fun N => ⟨queries_le H hR, fun x => (rej_ge H ρ hρ hltc N x).2.2⟩, ?_⟩
  intro ε hε0 hε1
  refine ⟨queries_le H hR, fun x => ?_⟩
  obtain ⟨ht0, ht1, hrej⟩ := rej_ge H ρ hρ hltc (amplifiedSamples κ ρ ε) x
  refine le_trans ?_ hrej
  set t : ℝ := ρ * (distCode H x : ℝ) / n with ht
  set N := amplifiedSamples κ ρ ε with hN
  set L : ℝ := Real.log (1 / ε) with hLdef
  have hL : 0 < L := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hε0).2 hε1)
  have hexpL : Real.exp (-L) = ε := by
    rw [hLdef, one_div, Real.log_inv, neg_neg, Real.exp_log hε0]
  have hNge : κ / ρ * L / (1 - ε) ≤ (N : ℝ) := Nat.le_ceil _
  have hpow : (1 - t) ^ N ≤ Real.exp (-(t * N)) := by
    have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    calc (1 - t) ^ N ≤ (Real.exp (-t)) ^ N := pow_le_pow_left₀ (by linarith) h1 N
      _ = Real.exp (-(t * N)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hκt : κ * (distCode H x : ℝ) / n = κ / ρ * t := by
    rw [ht]; field_simp
  rcases le_or_gt L (t * N) with hbig | hsmall
  · apply (min_le_right _ _).trans
    have : Real.exp (-(t * N)) ≤ ε := by
      rw [← hexpL]; exact Real.exp_le_exp.2 (by linarith)
    linarith
  · apply (min_le_left _ _).trans
    rw [hκt]
    have hy0 : 0 ≤ t * N := by positivity
    have hch := chord L (t * N) hL hy0 hsmall.le
    rw [hexpL] at hch
    have h1ε : 0 < 1 - ε := by linarith
    have hκρ : 0 ≤ κ / ρ := by have : 0 < κ := hρ.trans hκ; positivity
    have h2 : κ / ρ * t ≤ t * N / L * (1 - ε) := by
      have h3 : κ / ρ * L ≤ N * (1 - ε) := by
        have := (div_le_iff₀ h1ε).1 hNge; linarith
      have h4 : κ / ρ * t * L ≤ t * N * (1 - ε) := by nlinarith
      have h5 : t * N / L * (1 - ε) = t * N * (1 - ε) / L := by ring
      rw [h5, le_div_iff₀ hL]; linarith
    linarith


theorem l88 (C : CodeSetup) (W : PauliBasis) {P : Type*} [Fintype P] (m : ℕ)
    (sel : ℕ → Bool) (α : P × F2Vec C.M × F2Vec C.M → ℂ) :
    ∑ pxw, ‖α pxw‖ ^ 2 *
        min (C.κ * (distCode (C.H W) (mixSel m sel pxw.2.1 pxw.2.2) : ℝ) / C.M) (1 - C.ε) ≤
      validityRej (C.H W) (C.N W) m sel α := by
  unfold validityRej
  apply Finset.sum_le_sum; intro pxw _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hltc : IsLTC (C.H W) C.ρ := by
    cases W
    · exact C.ltcX
    · exact C.ltcZ
  have hκ : C.ρ < C.κW W := by
    cases W
    · exact C.ρ_lt_κX
    · exact C.ρ_lt_κZ
  have hκle : C.κ ≤ C.κW W := by
    cases W
    · exact min_le_left _ _
    · exact min_le_right _ _
  have h2 := ((main (C.H W) C.ρ (C.κW W) C.ρ_pos hltc (fun i => hw_le _) hκ).2 C.ε C.ε_pos
    C.ε_lt_one).2 (mixSel m sel pxw.2.1 pxw.2.2)
  refine le_trans (min_le_min ?_ le_rfl) h2
  gcongr

end Sol

open Matrix QIPCPQMA in
theorem solution (C : CodeSetup) (W : PauliBasis) {P : Type*} [Fintype P] (m r : ℕ)
    (hm : 0 < m) (hM : C.M = r * m) (sel : ℕ → Bool) (α : P × F2Vec C.M × F2Vec C.M → ℂ)
    (hα : nsq α = 1) :
    ∑ pxw, ‖α pxw‖ ^ 2 *
        min (C.κ * (distCode (C.H W) (mixSel m sel pxw.2.1 pxw.2.2) : ℝ) / C.M) (1 - C.ε) ≤
      validityRej (C.H W) (C.N W) m sel α := Sol.l88 C W m sel α
