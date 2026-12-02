-- Prove2me | solution 1 for Katyusha.SC.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-01T21:42:01.280171+00:00
-- url     : https://prove2.me/submissions/b22fd682-3aea-4272-b0aa-1b0c809039a2

import Definitions.hex_56.hex_98.Def_Katyusha_SC_run

open Katyusha.SC

lemma katyusha_descent {d : ℕ} (g : Vec d → ℝ) (G : Vec d → Vec d) (L : ℝ)
    (hg : ∀ x, HasGradientAt g (G x) x) (hG : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (x y : Vec d) :
    g y ≤ g x + inner ℝ (G x) (y - x) + L / 2 * ‖y - x‖ ^ 2 := by
  set v := y - x
  let φ : ℝ → ℝ := fun t => g (x + t • v) - t * inner ℝ (G x) v - L / 2 * t ^ 2 * ‖v‖ ^ 2
  have hder : ∀ t, HasDerivAt φ
      (inner ℝ (G (x + t • v)) v - inner ℝ (G x) v - L * t * ‖v‖ ^ 2) t := by
    intro t
    have hl : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have h1 : HasDerivAt (fun s : ℝ => g (x + s • v)) (inner ℝ (G (x + t • v)) v) t := by
      have h' := (hg (x + t • v)).hasFDerivAt.comp_hasDerivAt t hl
      rw [InnerProductSpace.toDual_apply_apply] at h'
      exact h'
    have h2 : HasDerivAt (fun s : ℝ => s * inner ℝ (G x) v) (inner ℝ (G x) v) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ (G x) v)
    have h3 : HasDerivAt (fun s : ℝ => L / 2 * s ^ 2 * ‖v‖ ^ 2) (L * t * ‖v‖ ^ 2) t := by
      refine (((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖v‖ ^ 2)).congr_deriv ?_
      push_cast; ring
    exact (h1.sub h2).sub h3
  have hanti : AntitoneOn φ (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t _ => (hder t).continuousAt.continuousWithinAt
    · exact fun t _ => (hder t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hder t).deriv]
      have hc : inner ℝ (G (x + t • v) - G x) v ≤ L * t * ‖v‖ ^ 2 := by
        calc inner ℝ (G (x + t • v) - G x) v ≤ ‖G (x + t • v) - G x‖ * ‖v‖ :=
              real_inner_le_norm _ _
          _ ≤ (L * ‖t • v‖) * ‖v‖ := by
              gcongr
              simpa using hG (x + t • v) x
          _ = L * t * ‖v‖ ^ 2 := by
              rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht)]; ring
      rw [inner_sub_left] at hc
      linarith
  have := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  simp only [φ, zero_smul, add_zero, one_smul, one_mul, zero_mul, mul_zero, sub_zero,
    one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  have hy : x + v = y := by simp [v]
  rw [hy] at this
  linarith

theorem solution {d n : ℕ} (p : Problem d n) (P : ℝ → Vec d → Vec d)
    (hp : IsValid p) (hP : IsProxMap p.ψ P) (snapshot x : Vec d) :
    (∀ i : Fin n, 0 ≤ progress p P snapshot x i) ∧
    objective p x - (1 / (n : ℝ)) * ∑ i, objective p (nextY p P snapshot x i) ≥
      (1 / (n : ℝ)) * ∑ i, progress p P snapshot x i -
      1 / (4 * p.smoothness) * ((1 / (n : ℝ)) * ∑ i,
        ‖SAGA.Convex.gradAvg p.grad x - estimator p snapshot x i‖ ^ 2) := by
  obtain ⟨hn, hL, -, hgrad, -, hlip, -⟩ := hp
  set L := p.smoothness
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- prox optimality at z = x
  have hprog : ∀ i, 0 ≤ progress p P snapshot x i := by
    intro i
    have hγ : (0 : ℝ) < 1 / (3 * L) := by positivity
    have h := hP _ hγ (x - (1 / (3 * L)) • estimator p snapshot x i) x
    simp only [progress, nextY]
    set g := estimator p snapshot x i
    set y := P (1 / (3 * L)) (x - (1 / (3 * L)) • g)
    have e1 : y - (x - (1 / (3 * L)) • g) = (y - x) + (1 / (3 * L)) • g := by abel
    have e2 : x - (x - (1 / (3 * L)) • g) = (1 / (3 * L)) • g := by abel
    rw [e1, e2, norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_of_nonneg hγ.le] at h
    have hk : 1 / (2 * (1 / (3 * L))) = 3 * L / 2 := by field_simp
    rw [hk] at h
    have : 3 * L / 2 * (2 * (1 / (3 * L) * inner ℝ (y - x) g)) = inner ℝ g (y - x) := by
      rw [real_inner_comm]; field_simp
    nlinarith [this]
  refine ⟨hprog, ?_⟩
  -- per-index bound
  have hper : ∀ i, objective p (nextY p P snapshot x i) ≤ objective p x - progress p P snapshot x i +
      1 / (4 * L) * ‖SAGA.Convex.gradAvg p.grad x - estimator p snapshot x i‖ ^ 2 := by
    intro i
    set g := estimator p snapshot x i
    set y := nextY p P snapshot x i
    have hd : ∀ j, p.f j y ≤ p.f j x + inner ℝ (p.grad j x) (y - x) + L / 2 * ‖y - x‖ ^ 2 :=
      fun j => katyusha_descent (p.f j) (p.grad j) L (hgrad j) (hlip j) x y
    have hf : SAGA.Convex.fAvg p.f y ≤ SAGA.Convex.fAvg p.f x +
        inner ℝ (SAGA.Convex.gradAvg p.grad x) (y - x) + L / 2 * ‖y - x‖ ^ 2 := by
      simp only [SAGA.Convex.fAvg, SAGA.Convex.gradAvg, inner_smul_left, sum_inner]
      have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hd j)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at this
      simp only [RCLike.conj_to_real]
      have h1n : (1 / (n : ℝ)) * (n * (L / 2 * ‖y - x‖ ^ 2)) = L / 2 * ‖y - x‖ ^ 2 := by
        field_simp
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1 / n)
      nlinarith [this, h1n]
    set D := SAGA.Convex.gradAvg p.grad x - g
    have hyoung : inner ℝ D (y - x) ≤ L * ‖y - x‖ ^ 2 + 1 / (4 * L) * ‖D‖ ^ 2 := by
      have h1 := real_inner_le_norm D (y - x)
      have h2 : ‖D‖ * ‖y - x‖ ≤ L * ‖y - x‖ ^ 2 + 1 / (4 * L) * ‖D‖ ^ 2 := by
        have : 0 ≤ (2 * L * ‖y - x‖ - ‖D‖) ^ 2 := sq_nonneg _
        have e : L * ‖y - x‖ ^ 2 + 1 / (4 * L) * ‖D‖ ^ 2 - ‖D‖ * ‖y - x‖ =
            (2 * L * ‖y - x‖ - ‖D‖) ^ 2 / (4 * L) := by field_simp; ring
        have : 0 ≤ (2 * L * ‖y - x‖ - ‖D‖) ^ 2 / (4 * L) := by positivity
        linarith
      linarith
    have hsplit : inner ℝ (SAGA.Convex.gradAvg p.grad x) (y - x) =
        inner ℝ g (y - x) + inner ℝ D (y - x) := by
      simp only [D, inner_sub_left]; ring
    simp only [objective, progress]
    rw [hsplit] at hf
    linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hper i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / n)
  have h1n : (1 / (n : ℝ)) * (n * objective p x) = objective p x := by field_simp
  rw [mul_add, mul_sub, h1n] at this
  rw [ge_iff_le]
  nlinarith [this]
