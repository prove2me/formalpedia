-- Prove2me | solution 1 for ClassNumberFormula.discr_squarefree_of_one_mod_four_of_finrank_two
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T20:16:27.27389+00:00
-- url     : https://prove2.me/submissions/d3f37214-3fc6-47d8-af23-a2567b388db5

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

open NumberField

private lemma exists_quadratic_basis_discr (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) :
    ∃ t n : ℤ, ∃ B : Module.Basis (Fin 2) ℤ (𝓞 K),
      B 0 = 1 ∧ (B 1) ^ 2 = (t : 𝓞 K) * B 1 - (n : 𝓞 K) ∧ discr K = t ^ 2 - 4 * n := by
  let b := NumberField.RingOfIntegers.basis K
  have hrank : Module.finrank ℤ (𝓞 K) = 2 := by
    rw [NumberField.RingOfIntegers.rank K, hK]
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 2 := by
    simpa [Module.finrank_eq_card_basis b] using hrank
  let eIdx : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let b2 : Module.Basis (Fin 2) ℤ (𝓞 K) := b.reindex eIdx
  have hdiscr_b2 : Algebra.discr ℤ b2 = discr K := by
    dsimp [b2, discr, b]
    rw [Module.Basis.coe_reindex]
    exact Algebra.discr_reindex ℤ b eIdx
  let c₀ : ℤ := b2.repr 1 0
  let c₁ : ℤ := b2.repr 1 1
  have h1_eq : (1 : 𝓞 K) = c₀ • b2 0 + c₁ • b2 1 := by
    have h := b2.sum_repr 1
    rw [Fin.sum_univ_two] at h
    exact h.symm
  have hgcd : Int.gcd c₀ c₁ = 1 := by
    let g : ℤ := (Int.gcd c₀ c₁ : ℤ)
    have hg0 : g ∣ c₀ := Int.gcd_dvd_left c₀ c₁
    have hg1 : g ∣ c₁ := Int.gcd_dvd_right c₀ c₁
    obtain ⟨c₀', hc₀⟩ := hg0
    obtain ⟨c₁', hc₁⟩ := hg1
    let w : 𝓞 K := c₀' • b2 0 + c₁' • b2 1
    have h1g : (1 : 𝓞 K) = algebraMap ℤ (𝓞 K) g * w := by
      calc (1 : 𝓞 K) = c₀ • b2 0 + c₁ • b2 1 := h1_eq
        _ = (g * c₀') • b2 0 + (g * c₁') • b2 1 := by rw [hc₀, hc₁]
        _ = g • (c₀' • b2 0 + c₁' • b2 1) := by module
        _ = algebraMap ℤ (𝓞 K) g * w := by rw [Algebra.smul_def]
    have hnorm : (1 : ℤ) = g ^ 2 * Algebra.norm ℤ w := by
      calc (1 : ℤ) = Algebra.norm ℤ (1 : 𝓞 K) := (map_one (Algebra.norm ℤ)).symm
        _ = Algebra.norm ℤ (algebraMap ℤ (𝓞 K) g * w) := by rw [← h1g]
        _ = Algebra.norm ℤ (algebraMap ℤ (𝓞 K) g) * Algebra.norm ℤ w := map_mul _ _ _
        _ = g ^ 2 * Algebra.norm ℤ w := by rw [Algebra.norm_algebraMap, hrank]
    have hdvd1 : g ^ 2 ∣ (1 : ℤ) := ⟨Algebra.norm ℤ w, hnorm⟩
    have hg_sq : g ^ 2 = 1 := by
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd1) with hpos | hneg
      · exact hpos
      · have hnn : 0 ≤ g ^ 2 := sq_nonneg g
        omega
    have hg_nonneg : 0 ≤ g := Int.natCast_nonneg _
    have hg_one : g = 1 := by
      have hgt : g ≤ 1 := by
        by_contra h2
        have h2' : 2 ≤ g := by omega
        have h4 : 4 ≤ g * g := mul_le_mul h2' h2' (by omega) (by omega)
        rw [← sq] at h4
        omega
      by_cases hg0 : g = 0
      · simp [hg0] at hg_sq
      · omega
    dsimp [g] at hg_one
    exact_mod_cast hg_one
  obtain ⟨d₀, d₁, hbez⟩ : ∃ d₀ d₁ : ℤ, c₀ * d₁ - d₀ * c₁ = 1 := by
    refine ⟨-Int.gcdB c₀ c₁, Int.gcdA c₀ c₁, ?_⟩
    have h := Int.gcd_eq_gcd_ab c₀ c₁
    rw [hgcd] at h
    push_cast at h
    linarith
  let α : 𝓞 K := d₀ • b2 0 + d₁ • b2 1
  let f : 𝓞 K →ₗ[ℤ] 𝓞 K := b2.constr ℤ ![1, α]
  let g_lin : 𝓞 K →ₗ[ℤ] 𝓞 K := b2.constr ℤ ![d₁ • b2 0 - c₁ • b2 1, -d₀ • b2 0 + c₀ • b2 1]
  have h0 : d₁ • (1 : 𝓞 K) - c₁ • α = b2 0 := by
    rw [h1_eq]
    dsimp [α]
    have hc1 : d₁ * c₀ - c₁ * d₀ = 1 := by linarith
    calc d₁ • (c₀ • b2 0 + c₁ • b2 1) - c₁ • (d₀ • b2 0 + d₁ • b2 1)
        = (d₁ * c₀ - c₁ * d₀) • b2 0 + (d₁ * c₁ - c₁ * d₁) • b2 1 := by module
      _ = (1 : ℤ) • b2 0 + (0 : ℤ) • b2 1 := by rw [hc1, show d₁ * c₁ - c₁ * d₁ = 0 by ring]
      _ = b2 0 := by simp
  have h1 : (-d₀) • (1 : 𝓞 K) + c₀ • α = b2 1 := by
    rw [h1_eq]
    dsimp [α]
    have hc2 : -d₀ * c₁ + c₀ * d₁ = 1 := by linarith
    calc (-d₀) • (c₀ • b2 0 + c₁ • b2 1) + c₀ • (d₀ • b2 0 + d₁ • b2 1)
        = (-d₀ * c₀ + c₀ * d₀) • b2 0 + (-d₀ * c₁ + c₀ * d₁) • b2 1 := by module
      _ = (0 : ℤ) • b2 0 + (1 : ℤ) • b2 1 := by rw [show -d₀ * c₀ + c₀ * d₀ = 0 by ring, hc2]
      _ = b2 1 := by simp
  have hf0 : g_lin 1 = b2 0 := by
    rw [h1_eq]
    simp only [map_add, map_smul, g_lin, Module.Basis.constr_basis, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hc3 : c₀ * d₁ - c₁ * d₀ = 1 := by linarith
    calc c₀ • (d₁ • b2 0 - c₁ • b2 1) + c₁ • (-d₀ • b2 0 + c₀ • b2 1)
        = (c₀ * d₁ - c₁ * d₀) • b2 0 + (-c₀ * c₁ + c₁ * c₀) • b2 1 := by module
      _ = (1 : ℤ) • b2 0 + (0 : ℤ) • b2 1 := by rw [hc3, show -c₀ * c₁ + c₁ * c₀ = 0 by ring]
      _ = b2 0 := by simp
  have hf1 : g_lin α = b2 1 := by
    dsimp [α]
    simp only [map_add, map_smul, g_lin, Module.Basis.constr_basis, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hc4 : -d₀ * c₁ + d₁ * c₀ = 1 := by linarith
    calc d₀ • (d₁ • b2 0 - c₁ • b2 1) + d₁ • (-d₀ • b2 0 + c₀ • b2 1)
        = (d₀ * d₁ - d₁ * d₀) • b2 0 + (-d₀ * c₁ + d₁ * c₀) • b2 1 := by module
      _ = (0 : ℤ) • b2 0 + (1 : ℤ) • b2 1 := by rw [show d₀ * d₁ - d₁ * d₀ = 0 by ring, hc4]
      _ = b2 1 := by simp
  have hfg : ∀ x : 𝓞 K, f (g_lin x) = x := by
    intro x
    rw [← b2.sum_repr x, Fin.sum_univ_two]
    simp only [map_add, map_sub, map_smul, f, g_lin, Module.Basis.constr_basis,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← h0, ← h1]
  have hgf : ∀ x : 𝓞 K, g_lin (f x) = x := by
    intro x
    rw [← b2.sum_repr x, Fin.sum_univ_two]
    simp only [map_add, map_smul, f, Module.Basis.constr_basis, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hf0, hf1]
  let e : 𝓞 K ≃ₗ[ℤ] 𝓞 K := LinearEquiv.ofLinearMap f g_lin (LinearMap.ext hfg) (LinearMap.ext hgf)
  let B : Module.Basis (Fin 2) ℤ (𝓞 K) := b2.map e
  have hB0 : B 0 = 1 := by dsimp [B, e, f]; simp
  have hB1 : B 1 = α := by dsimp [B, e, f]; simp
  let P : Matrix (Fin 2) (Fin 2) ℤ := !![c₀, d₀; c₁, d₁]
  have hvec : (B : Fin 2 → 𝓞 K) = Matrix.vecMul (b2 : Fin 2 → 𝓞 K) (P.map (algebraMap ℤ (𝓞 K))) := by
    funext j
    have h01 : j = 0 ∨ j = 1 := by
      rcases j with ⟨k, hk⟩
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp
    rcases h01 with rfl | rfl
    · rw [hB0, h1_eq, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      simp only [Matrix.map_apply, P, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      simp [Algebra.smul_def, mul_comm]
    · rw [hB1, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      dsimp [α]
      simp only [P, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      simp [Algebra.smul_def, mul_comm]
  have hP_det : P.det = 1 := by
    simp [P, Matrix.det_fin_two]
    exact hbez
  have hdiscr_B : Algebra.discr ℤ B = discr K := by
    rw [← hdiscr_b2, hvec, Algebra.discr_of_matrix_vecMul b2 P, hP_det, one_pow, one_mul]
  let t : ℤ := B.repr (α ^ 2) 1
  let n : ℤ := -B.repr (α ^ 2) 0
  have hα2 : α ^ 2 = (t : 𝓞 K) * α - (n : 𝓞 K) := by
    have h := B.sum_repr (α ^ 2)
    rw [Fin.sum_univ_two, hB0, hB1] at h
    calc α ^ 2 = B.repr (α ^ 2) 0 • (1 : 𝓞 K) + B.repr (α ^ 2) 1 • α := h.symm
      _ = (-n) • (1 : 𝓞 K) + t • α := by dsimp [t, n]; ring_nf
      _ = (t : 𝓞 K) * α - (n : 𝓞 K) := by simp [Algebra.smul_def]; ring
  have htr1 : Algebra.trace ℤ (𝓞 K) (1 : 𝓞 K) = 2 := by
    rw [← (algebraMap ℤ (𝓞 K)).map_one, Algebra.trace_algebraMap, hrank]
    simp
  have htrα : Algebra.trace ℤ (𝓞 K) α = t := by
    rw [Algebra.trace_eq_matrix_trace B α]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Algebra.leftMulMatrix_apply,
      LinearMap.toMatrix_apply]
    change (B.repr (α * B 0)) 0 + (B.repr (α * B 1)) 1 = t
    rw [hB0, hB1, mul_one]
    have h0 : B.repr α 0 = 0 := by rw [← hB1]; simp
    have h1_val : B.repr (α * α) 1 = t := by rw [← sq]
    rw [h0, h1_val, zero_add]
  have htrα2 : Algebra.trace ℤ (𝓞 K) (α ^ 2) = t ^ 2 - 2 * n := by
    have ht_smul : (t : 𝓞 K) * α = t • α := by simp [Algebra.smul_def]
    rw [hα2, ht_smul, map_sub, map_smul, htrα,
      show (n : 𝓞 K) = algebraMap ℤ (𝓞 K) n from rfl, Algebra.trace_algebraMap, hrank]
    simp
    ring
  have hdiscr_val : Algebra.discr ℤ B = t ^ 2 - 4 * n := by
    rw [Algebra.discr_def, Matrix.det_fin_two]
    change Algebra.trace ℤ (𝓞 K) (B 0 * B 0) * Algebra.trace ℤ (𝓞 K) (B 1 * B 1) -
      Algebra.trace ℤ (𝓞 K) (B 0 * B 1) * Algebra.trace ℤ (𝓞 K) (B 1 * B 0) = t ^ 2 - 4 * n
    simp only [hB0, hB1, one_mul, mul_one, ← sq, one_pow]
    rw [htr1, htrα, htrα2]
    ring
  exact ⟨t, n, B, hB0, by rw [hB1]; exact hα2, by rw [← hdiscr_B, hdiscr_val]⟩

private lemma not_odd_prime_sq_dvd_quad (K : Type*) [Field K] [NumberField K]
    (t n : ℤ) (B : Module.Basis (Fin 2) ℤ (𝓞 K))
    (hB0 : B 0 = 1) (hα2 : (B 1) ^ 2 = (t : 𝓞 K) * B 1 - (n : 𝓞 K))
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ ((p : ℤ) ^ 2 ∣ t ^ 2 - 4 * n) := by
  rintro ⟨k, hk⟩
  let α : 𝓞 K := B 1
  let β : K := (2 * (α : K) - (t : K)) / (p : K)
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hαK : (α : K) ^ 2 = (t : K) * (α : K) - (n : K) := by
    have h := congrArg (algebraMap (𝓞 K) K) hα2
    simpa [α, map_pow, map_sub, map_mul, map_intCast] using h
  have hβ2 : β ^ 2 = (k : K) := by
    have hp2K : ((p : K) ^ 2) ≠ 0 := pow_ne_zero 2 hpK
    dsimp [β]
    rw [div_pow, div_eq_iff hp2K]
    have hdiscrK : (t : K) ^ 2 - 4 * (n : K) = (p : K) ^ 2 * (k : K) := by exact_mod_cast hk
    calc (2 * (α : K) - (t : K)) ^ 2
        = 4 * (α : K) ^ 2 - 4 * (t : K) * (α : K) + (t : K) ^ 2 := by ring
      _ = 4 * ((t : K) * (α : K) - (n : K)) - 4 * (t : K) * (α : K) + (t : K) ^ 2 := by rw [hαK]
      _ = (t : K) ^ 2 - 4 * (n : K) := by ring
      _ = (k : K) * (p : K) ^ 2 := by rw [hdiscrK]; ring
  have hβ_int : IsIntegral ℤ β := ⟨Polynomial.X ^ 2 - Polynomial.C k,
    Polynomial.monic_X_pow_sub_C k (by norm_num), by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, eq_intCast, hβ2, sub_self]⟩
  let β' : 𝓞 K := ⟨β, hβ_int⟩
  have hpβ' : (p : 𝓞 K) * β' = 2 * α - (t : 𝓞 K) := by
    apply Subtype.ext
    change (p : K) * β = 2 * (α : K) - (t : K)
    dsimp [β]
    field_simp [hpK]
  have hv : (p : ℤ) * B.repr β' 1 = 2 := by
    have h := congrArg (fun x => B.repr x 1) hpβ'
    have hlhs : B.repr ((p : 𝓞 K) * β') 1 = (p : ℤ) * B.repr β' 1 := by
      have : (p : 𝓞 K) * β' = (p : ℤ) • β' := by simp [Algebra.smul_def]
      rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hrhs : B.repr (2 * α - (t : 𝓞 K)) 1 = 2 := by
      have h2α : (2 : 𝓞 K) * α = (2 : ℤ) • B 1 := by simp [α, Algebra.smul_def]
      have ht0 : (t : 𝓞 K) = t • B 0 := by rw [hB0]; simp [Algebra.smul_def]
      rw [map_sub, h2α, ht0, map_smul, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
        Finsupp.smul_apply, B.repr_self, B.repr_self]
      simp
    linarith
  have hp_dvd_2 : p ∣ 2 := by
    have : (p : ℤ) ∣ 2 := ⟨B.repr β' 1, hv.symm⟩
    exact_mod_cast this
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hp_dvd_2 |>.resolve_left hp.ne_one)

theorem solution (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (h : discr K % 4 = 1) :
    Squarefree (discr K) := by
  obtain ⟨t, n, B, hB0, hα2, hdiscr⟩ := exists_quadratic_basis_discr K hK
  intro x hx
  by_contra hnu
  have hx_ne : x ≠ 0 := by
    rintro rfl
    rw [zero_mul, zero_dvd_iff] at hx
    omega
  have hx_ge : 2 ≤ x.natAbs := by
    by_contra hlt
    have : x.natAbs = 1 := by omega
    exact hnu (Int.isUnit_iff_natAbs_eq.mpr this)
  let p := x.natAbs.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpx : p ∣ x.natAbs := Nat.minFac_dvd _
  have hp_sq_dvd : (p : ℤ) ^ 2 ∣ discr K := by
    have h1 : (p : ℤ) ∣ x := Int.natCast_dvd.mpr hpx
    have h2 : (p : ℤ) ^ 2 ∣ x * x := by
      rw [sq]
      exact mul_dvd_mul h1 h1
    exact h2.trans hx
  have hp2 : p ≠ 2 := by
    intro hp2
    rw [hp2] at hp_sq_dvd
    have h2_dvd : (2 : ℤ) ∣ discr K := dvd_trans ⟨(2 : ℤ), by norm_num⟩ hp_sq_dvd
    omega
  rw [hdiscr] at hp_sq_dvd
  exact not_odd_prime_sq_dvd_quad K t n B hB0 hα2 p hp hp2 hp_sq_dvd
