-- Prove2me | solution 1 for AtomicOrbitalSim.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:05:27.132339+00:00
-- url     : https://prove2.me/submissions/bf2edc5d-d66f-4229-98b4-5e1b716b1a2b

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic
import Definitions.hex_fe.hex_79.Def_AtomicOrbitalSim_DecayClass
import Theorems.hex_e0.hex_80.Thm_AtomicOrbitalSim_lemma_13

set_option autoImplicit false

open AtomicOrbitalSim

section spectral

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- Entries of `U * diagonal g * Uᴴ`. -/
private lemma conj_diag_entry (U : Matrix ι ι 𝕜) (g : ι → 𝕜) (a b : ι) :
    (U * Matrix.diagonal g * star U) a b = ∑ i, U a i * g i * star (U b i) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply]

private lemma invSqrt_entry {S : Matrix ι ι 𝕜} (hS : S.IsHermitian) (a b : ι) :
    invSqrt S a b = ∑ i, (hS.eigenvectorUnitary : Matrix ι ι 𝕜) a i *
      (((Real.sqrt (hS.eigenvalues i))⁻¹ : ℝ) : 𝕜) *
        star ((hS.eigenvectorUnitary : Matrix ι ι 𝕜) b i) := by
  unfold invSqrt
  rw [hS.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, conj_diag_entry]
  rfl

private lemma X_pow_entry {S : Matrix ι ι 𝕜} (hS : S.IsHermitian) (c : ℝ) (m : ℕ) (a b : ι) :
    ((1 - ((c⁻¹ : ℝ) : 𝕜) • S) ^ m) a b = ∑ i, (hS.eigenvectorUnitary : Matrix ι ι 𝕜) a i *
      (((1 - hS.eigenvalues i / c) ^ m : ℝ) : 𝕜) *
        star ((hS.eigenvectorUnitary : Matrix ι ι 𝕜) b i) := by
  set U := hS.eigenvectorUnitary
  have hspec := hS.spectral_theorem
  have hX : (1 - ((c⁻¹ : ℝ) : 𝕜) • S) = Unitary.conjStarAlgAut 𝕜 _ U
      (Matrix.diagonal (fun i => (((1 - hS.eigenvalues i / c) : ℝ) : 𝕜))) := by
    conv_lhs => rw [hspec]
    have hD : Matrix.diagonal (fun i => (((1 - hS.eigenvalues i / c) : ℝ) : 𝕜)) =
        1 - ((c⁻¹ : ℝ) : 𝕜) • Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues) := by
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Function.comp_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    rw [hD, map_sub, map_one, map_smul]
  rw [hX, ← map_pow, Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply, conj_diag_entry]
  simp only [Pi.pow_apply]
  push_cast
  rfl

private lemma unitary_row (U : Matrix ι ι 𝕜) (hU : U ∈ Matrix.unitaryGroup ι 𝕜) (a : ι) :
    ∑ i, ‖U a i‖ ^ 2 = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp hU
  have h2 := congrFun (congrFun h a) a
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
  simp only [Matrix.star_apply] at h2
  have h3 : ∑ i, U a i * star (U a i) = ((∑ i, ‖U a i‖ ^ 2 : ℝ) : 𝕜) := by
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [RCLike.star_def, RCLike.mul_conj]
  rw [h3] at h2
  exact_mod_cast h2

/-- Entries of `X^m` are bounded by `q^m` when all `|1 - λ_i/c| ≤ q`. -/
private lemma X_pow_entry_le {S : Matrix ι ι 𝕜} (hS : S.IsHermitian) (c q : ℝ) (hq : 0 ≤ q)
    (hx : ∀ i, |1 - hS.eigenvalues i / c| ≤ q) (m : ℕ) (a b : ι) :
    ‖((1 - ((c⁻¹ : ℝ) : 𝕜) • S) ^ m) a b‖ ≤ q ^ m := by
  rw [X_pow_entry hS c m a b]
  set U := (hS.eigenvectorUnitary : Matrix ι ι 𝕜)
  have hU : U ∈ Matrix.unitaryGroup ι 𝕜 := hS.eigenvectorUnitary.2
  have ha := unitary_row U hU a
  have hb := unitary_row U hU b
  calc ‖∑ i, U a i * (((1 - hS.eigenvalues i / c) ^ m : ℝ) : 𝕜) * star (U b i)‖
      ≤ ∑ i, ‖U a i * (((1 - hS.eigenvalues i / c) ^ m : ℝ) : 𝕜) * star (U b i)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i, q ^ m * ((‖U a i‖ ^ 2 + ‖U b i‖ ^ 2) / 2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, norm_mul, norm_star, RCLike.norm_ofReal, abs_pow]
        have h1 : |1 - hS.eigenvalues i / c| ^ m ≤ q ^ m :=
          pow_le_pow_left₀ (abs_nonneg _) (hx i) m
        have h2 : ‖U a i‖ * ‖U b i‖ ≤ (‖U a i‖ ^ 2 + ‖U b i‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖U a i‖ - ‖U b i‖)]
        have h3 : 0 ≤ |1 - hS.eigenvalues i / c| ^ m := by positivity
        calc ‖U a i‖ * |1 - hS.eigenvalues i / c| ^ m * ‖U b i‖
            = |1 - hS.eigenvalues i / c| ^ m * (‖U a i‖ * ‖U b i‖) := by ring
          _ ≤ q ^ m * ((‖U a i‖ ^ 2 + ‖U b i‖ ^ 2) / 2) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = q ^ m := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, ha, hb]
        ring

/-- The eigenvalues lie in `[A, B]`. -/
private lemma eig_bounds {S : Matrix ι ι 𝕜} (hS : S.IsHermitian) (A B : ℝ)
    (hR : ∀ v : ι → 𝕜, A * ∑ i, ‖v i‖ ^ 2 ≤ RCLike.re (star v ⬝ᵥ S.mulVec v) ∧
      RCLike.re (star v ⬝ᵥ S.mulVec v) ≤ B * ∑ i, ‖v i‖ ^ 2) (i : ι) :
    A ≤ hS.eigenvalues i ∧ hS.eigenvalues i ≤ B := by
  have hev := hS.eigenvalues_eq i
  have hu : ∑ k, ‖(hS.eigenvectorBasis i) k‖ ^ 2 = 1 := by
    have h1 : ‖hS.eigenvectorBasis i‖ = 1 := hS.eigenvectorBasis.orthonormal.1 i
    rw [EuclideanSpace.norm_eq] at h1
    have h2 := Real.sqrt_eq_one.mp h1
    exact h2
  obtain ⟨h1, h2⟩ := hR (⇑(hS.eigenvectorBasis i))
  rw [hu, mul_one] at h1 h2
  rw [hev]
  exact ⟨h1, h2⟩

end spectral

/-- The coefficients of `(1-x)^{-1/2}`. -/
private noncomputable def bc (m : ℕ) : ℝ := Ring.choose ((1 / 2 : ℝ) + m - 1) m

private lemma series_hasSum (x : ℝ) (hx : |x| < 1) :
    HasSum (fun m => bc m * x ^ m) (1 / (1 - x) ^ (1 / 2 : ℝ)) := by
  have hy : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
    exact ENNReal.ofReal_lt_one.mpr hx
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)).hasSum hy
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at h
  exact h

private lemma series_summable (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) :
    Summable (fun m => |bc m| * ρ ^ m) := by
  have hrad := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)).r_le
  have hlt : ((ρ.toNNReal : NNReal) : ENNReal) <
      (FormalMultilinearSeries.ofScalars ℝ
        (fun n => Ring.choose ((1 / 2 : ℝ) + n - 1) n)).radius := by
    refine lt_of_lt_of_le ?_ hrad
    rw [ENNReal.coe_lt_one_iff, Real.toNNReal_lt_one]
    exact hρ
  have hs := FormalMultilinearSeries.summable_norm_mul_pow _ hlt
  simp only [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
    Real.coe_toNNReal ρ hρ0] at hs
  exact hs

/-- Entry bounds give block-Frobenius bounds. -/
private lemma blockFrob_le_of_entry {n L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜) (I J : Fin n) (m : ℝ) (hm : 0 ≤ m)
    (h : ∀ i j, ‖M (I, i) (J, j)‖ ≤ m) : blockFrob M I J ≤ L * m := by
  unfold blockFrob
  have hsq : Real.sqrt (∑ i : Fin L, ∑ j : Fin L, m ^ 2) = L * m := by
    have : ∑ i : Fin L, ∑ j : Fin L, m ^ 2 = ((L : ℝ) * m) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [this, Real.sqrt_sq (by positivity)]
  rw [← hsq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact pow_le_pow_left₀ (norm_nonneg _) (h i j) 2

private lemma entry_le_blockFrob {n L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜) (I J : Fin n) (i j : Fin L) :
    ‖M (I, i) (J, j)‖ ≤ blockFrob M I J := by
  unfold blockFrob
  rw [← Real.sqrt_sq (norm_nonneg (M (I, i) (J, j)))]
  apply Real.sqrt_le_sqrt
  calc ‖M (I, i) (J, j)‖ ^ 2 ≤ ∑ j' : Fin L, ‖M (I, i) (J, j')‖ ^ 2 :=
        Finset.single_le_sum (f := fun j' => ‖M (I, i) (J, j')‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i' : Fin L, ∑ j' : Fin L, ‖M (I, i') (J, j')‖ ^ 2 :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin L, ‖M (I, i') (J, j')‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i)

/-- `min(u, v) ≤ u^{1-θ} v^θ`. -/
private lemma interp (u v θ w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hw1 : w ≤ u) (hw2 : w ≤ v) : w ≤ u ^ (1 - θ) * v ^ θ := by
  have h1 : (1 - θ) + θ ≠ 0 := by ring_nf; norm_num
  rcases le_total u v with h | h
  · calc w ≤ u := hw1
      _ = u ^ (1 - θ) * u ^ θ := by rw [← Real.rpow_add' hu h1]; simp
      _ ≤ u ^ (1 - θ) * v ^ θ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu h hθ0) (Real.rpow_nonneg hu _)
  · calc w ≤ v := hw2
      _ = v ^ (1 - θ) * v ^ θ := by rw [← Real.rpow_add' hv h1]; simp
      _ ≤ u ^ (1 - θ) * v ^ θ :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hv h (by linarith)) (Real.rpow_nonneg hv _)

/-- The scalar identity `λ^{-1/2} = B^{-1/2} Σ_m bc_m (1 - λ/B)^m`. -/
private lemma scalar_series (B lam q₀ : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hq₀1 : q₀ < 1)
    (hx : |1 - lam / B| ≤ q₀) :
    HasSum (fun m => (Real.sqrt B)⁻¹ * (bc m * (1 - lam / B) ^ m)) (Real.sqrt lam)⁻¹ := by
  have hxi : |1 - lam / B| < 1 := lt_of_le_of_lt hx hq₀1
  have h1 := series_hasSum (1 - lam / B) hxi
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hval : 1 / (1 - (1 - lam / B)) ^ (1 / 2 : ℝ) = Real.sqrt B / Real.sqrt lam := by
    rw [sub_sub_cancel, ← Real.sqrt_eq_rpow, Real.sqrt_div hlam.le, one_div_div]
  rw [hval] at h1
  have h2 := h1.mul_left (Real.sqrt B)⁻¹
  have hval2 : (Real.sqrt B)⁻¹ * (Real.sqrt B / Real.sqrt lam) = (Real.sqrt lam)⁻¹ := by
    rw [mul_div_assoc', inv_mul_cancel₀ hsB.ne', one_div]
  rw [hval2] at h2
  exact h2

private lemma entry_series {n L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (S : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜) (hS : S.IsHermitian) (B q₀ : ℝ) (hB : 0 < B)
    (hq₀1 : q₀ < 1) (hx : ∀ i, |1 - hS.eigenvalues i / B| ≤ q₀)
    (hlam : ∀ i, 0 < hS.eigenvalues i) (a b : Fin n × Fin L) :
    HasSum (fun m => (((Real.sqrt B)⁻¹ * bc m : ℝ) : 𝕜) * ((1 - ((B⁻¹ : ℝ) : 𝕜) • S) ^ m) a b)
      (invSqrt S a b) := by
  set U := (hS.eigenvectorUnitary : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜)
  have hi : ∀ i, HasSum (fun m => U a i * ((((Real.sqrt B)⁻¹ * (bc m *
      (1 - hS.eigenvalues i / B) ^ m)) : ℝ) : 𝕜) * star (U b i))
      (U a i * (((Real.sqrt (hS.eigenvalues i))⁻¹ : ℝ) : 𝕜) * star (U b i)) := by
    intro i
    have h2 := scalar_series B (hS.eigenvalues i) q₀ hB (hlam i) hq₀1 (hx i)
    have h3 := (RCLike.hasSum_ofReal (𝕜 := 𝕜)).mpr h2
    exact (h3.mul_left (U a i)).mul_right (star (U b i))
  have hall := hasSum_sum (s := Finset.univ) (fun i _ => hi i)
  rw [← invSqrt_entry hS a b] at hall
  have e : (fun m => ∑ i ∈ Finset.univ, U a i * ((((Real.sqrt B)⁻¹ * (bc m *
      (1 - hS.eigenvalues i / B) ^ m)) : ℝ) : 𝕜) * star (U b i)) =
      (fun m => (((Real.sqrt B)⁻¹ * bc m : ℝ) : 𝕜) * ((1 - ((B⁻¹ : ℝ) : 𝕜) • S) ^ m) a b) := by
    funext m
    rw [X_pow_entry hS B m a b, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    push_cast
    ring
  rw [e] at hall
  exact hall

private lemma X_decay {d n L : ℕ} {𝕜 : Type*} [RCLike 𝕜] (r : Fin n → EuclideanSpace ℝ (Fin d))
    (ζ β B : ℝ) (hβ : 0 < β) (hB : 0 < B) (S : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜)
    (hdec : DecayBound r ζ β S) :
    DecayBound r ζ (1 + L * β / B) (1 - ((B⁻¹ : ℝ) : 𝕜) • S) := by
  intro I J
  set X := 1 - ((B⁻¹ : ℝ) : 𝕜) • S with hX
  have hent : ∀ i j, ‖X (I, i) (J, j)‖ ≤
      (if I = J then 1 else 0) + B⁻¹ * ((L : ℝ) * β * Real.exp (-ζ * ‖r I - r J‖)) := by
    intro i j
    rw [hX, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : ‖(1 : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜) (I, i) (J, j)‖ ≤
        (if I = J then 1 else 0) := by
      rw [Matrix.one_apply]
      split_ifs with h h'
      · simp
      · exact absurd (congrArg Prod.fst h) h'
      · simp
      · simp
    have h2 : ‖((B⁻¹ : ℝ) : 𝕜) * S (I, i) (J, j)‖ ≤
        B⁻¹ * ((L : ℝ) * β * Real.exp (-ζ * ‖r I - r J‖)) := by
      rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hB)]
      exact mul_le_mul_of_nonneg_left ((entry_le_blockFrob S I J i j).trans (hdec I J))
        (inv_pos.mpr hB).le
    calc ‖(1 : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜) (I, i) (J, j) -
          ((B⁻¹ : ℝ) : 𝕜) * S (I, i) (J, j)‖
        ≤ ‖(1 : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜) (I, i) (J, j)‖ +
            ‖((B⁻¹ : ℝ) : 𝕜) * S (I, i) (J, j)‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add h1 h2
  have hif : (0:ℝ) ≤ (if I = J then (1:ℝ) else 0) := by split_ifs <;> norm_num
  have hm0 : 0 ≤ (if I = J then (1:ℝ) else 0) +
      B⁻¹ * ((L : ℝ) * β * Real.exp (-ζ * ‖r I - r J‖)) := by positivity
  refine le_trans (blockFrob_le_of_entry X I J _ hm0 hent) ?_
  have hLβ : B⁻¹ * ((L : ℝ) * β) = L * β / B := by rw [inv_mul_eq_div]
  by_cases hIJ : I = J
  · subst hIJ
    simp only [if_true, sub_self, norm_zero, mul_zero, Real.exp_zero, mul_one]
    rw [hLβ]
  · simp only [hIJ, if_false, zero_add]
    have hE : 0 ≤ Real.exp (-ζ * ‖r I - r J‖) := (Real.exp_pos _).le
    have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg L
    have h1 : B⁻¹ * ((L : ℝ) * β) ≤ 1 + L * β / B := by
      rw [hLβ]
      linarith
    have h2 : B⁻¹ * ((L : ℝ) * β * Real.exp (-ζ * ‖r I - r J‖)) ≤
        (1 + L * β / B) * Real.exp (-ζ * ‖r I - r J‖) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 hE
    calc (L : ℝ) * (B⁻¹ * ((L : ℝ) * β * Real.exp (-ζ * ‖r I - r J‖)))
        ≤ (L : ℝ) * ((1 + L * β / B) * Real.exp (-ζ * ‖r I - r J‖)) :=
          mul_le_mul_of_nonneg_left h2 hL0
      _ = _ := by ring

/-- Entry bounds for the powers of `X`. -/
private lemma X_pow_bound {d n L : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hd : 1 ≤ d) (hL : 1 ≤ L)
    (r : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) (hδ : 0 < δ) (hsep : IsSeparated r δ)
    (ζ ζ' β' q₀ ρ θ : ℝ) (hζ : 0 < ζ) (hζ'0 : 0 < ζ') (hζ'lt : ζ' < ζ) (hβ' : 0 < β')
    (hq₀ : 0 < q₀) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hR1 : 1 ≤ (L : ℝ) * β' * (1 + cDecay (ζ - ζ') δ d))
    (hK1 : 1 ≤ ((L : ℝ) * β') ^ θ)
    (hkey : q₀ ^ (1 - θ) * ((L : ℝ) * β' * (1 + cDecay (ζ - ζ') δ d)) ^ θ ≤ ρ)
    (X : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜) (hXdec : DecayBound r ζ β' X)
    (hXq : ∀ (m : ℕ) (a b : Fin n × Fin L), ‖(X ^ m) a b‖ ≤ q₀ ^ m)
    (m : ℕ) (a b : Fin n × Fin L) :
    ‖(X ^ m) a b‖ ≤ ((L : ℝ) * β') ^ θ * ρ ^ m * Real.exp (-(θ * ζ') * ‖r a.1 - r b.1‖) := by
  set R := (L : ℝ) * β' * (1 + cDecay (ζ - ζ') δ d) with hR
  set K := ((L : ℝ) * β') ^ θ with hK
  have hR0 : 0 < R := by linarith
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hkey
  obtain ⟨I, i⟩ := a
  obtain ⟨J, j⟩ := b
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [pow_zero, Matrix.one_apply]
    split_ifs with h
    · have hIJ : I = J := congrArg Prod.fst h
      subst hIJ
      simp only [norm_one, pow_zero, mul_one, sub_self, norm_zero, mul_zero, Real.exp_zero]
      exact hK1
    · simp only [norm_zero]
      positivity
  · have hu : ‖(X ^ m) (I, i) (J, j)‖ ≤ q₀ ^ m := hXq m (I, i) (J, j)
    have h13 := lemma_13 (𝕜 := 𝕜) d L hd hL ζ β' δ ζ' hζ hβ' hδ hζ'0 hζ'lt n r hsep X hXdec m hm
    have hv : ‖(X ^ m) (I, i) (J, j)‖ ≤
        (L : ℝ) * (β' * R ^ (m - 1)) * Real.exp (-ζ' * ‖r I - r J‖) :=
      (entry_le_blockFrob (X ^ m) I J i j).trans (h13 I J)
    have hw := interp (q₀ ^ m) ((L : ℝ) * (β' * R ^ (m - 1)) * Real.exp (-ζ' * ‖r I - r J‖)) θ
      _ (by positivity) (by positivity) hθ0.le hθ1 hu hv
    refine hw.trans ?_
    have e1 : (q₀ ^ m) ^ (1 - θ) = (q₀ ^ (1 - θ)) ^ m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq₀.le, mul_comm, Real.rpow_mul hq₀.le,
        Real.rpow_natCast]
    have e2 : ((L : ℝ) * (β' * R ^ (m - 1)) * Real.exp (-ζ' * ‖r I - r J‖)) ^ θ =
        K * (R ^ θ) ^ (m - 1) * Real.exp (-(θ * ζ') * ‖r I - r J‖) := by
      have hE := Real.exp_pos (-ζ' * ‖r I - r J‖)
      rw [show (L : ℝ) * (β' * R ^ (m - 1)) * Real.exp (-ζ' * ‖r I - r J‖) =
        ((L : ℝ) * β') * R ^ (m - 1) * Real.exp (-ζ' * ‖r I - r J‖) by ring]
      rw [Real.mul_rpow (by positivity) hE.le, Real.mul_rpow (by positivity) (by positivity)]
      rw [← Real.rpow_natCast R, ← Real.rpow_mul hR0.le, mul_comm ((m - 1 : ℕ) : ℝ) θ,
        Real.rpow_mul hR0.le, Real.rpow_natCast]
      rw [← Real.exp_mul]
      congr 2
      ring
    rw [e1, e2]
    have hRθ1 : 1 ≤ R ^ θ := Real.one_le_rpow hR1 hθ0.le
    have hpow : (R ^ θ) ^ (m - 1) ≤ (R ^ θ) ^ m := pow_le_pow_right₀ hRθ1 (Nat.sub_le _ _)
    have hq0 : 0 ≤ q₀ ^ (1 - θ) := Real.rpow_nonneg hq₀.le _
    have hmul : (q₀ ^ (1 - θ)) ^ m * (R ^ θ) ^ m ≤ ρ ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hkey m
    have hE := (Real.exp_pos (-(θ * ζ') * ‖r I - r J‖)).le
    have hK0 : 0 ≤ K := by linarith
    calc (q₀ ^ (1 - θ)) ^ m * (K * (R ^ θ) ^ (m - 1) * Real.exp (-(θ * ζ') * ‖r I - r J‖))
        ≤ (q₀ ^ (1 - θ)) ^ m * (K * (R ^ θ) ^ m * Real.exp (-(θ * ζ') * ‖r I - r J‖)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hE
          exact mul_le_mul_of_nonneg_left hpow hK0
      _ = K * ((q₀ ^ (1 - θ)) ^ m * (R ^ θ) ^ m) * Real.exp (-(θ * ζ') * ‖r I - r J‖) := by ring
      _ ≤ K * ρ ^ m * Real.exp (-(θ * ζ') * ‖r I - r J‖) := by
          apply mul_le_mul_of_nonneg_right _ hE
          exact mul_le_mul_of_nonneg_left hmul hK0

/-- Choice of the interpolation exponent. -/
private lemma choose_theta (q₀ ρ R : ℝ) (hq₀ : 0 < q₀) (hρq : q₀ < ρ) (hR : 0 < R) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ q₀ ^ (1 - θ) * R ^ θ ≤ ρ := by
  have hρ0 : 0 < ρ := lt_trans hq₀ hρq
  obtain ⟨N0, hN0⟩ := pow_unbounded_of_one_lt (R / q₀) ((one_lt_div hq₀).mpr hρq)
  have hN0pos : (0:ℝ) ≤ N0 := Nat.cast_nonneg N0
  refine ⟨1 / ((N0 : ℝ) + 1), by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  have hcond : q₀ ^ N0 * R ≤ ρ ^ (N0 + 1) := by
    have h1 : R / q₀ < ρ ^ N0 / q₀ ^ N0 := by rw [← div_pow]; exact hN0
    have h1' : R * q₀ ^ N0 < ρ ^ N0 * q₀ := by
      rw [div_lt_div_iff₀ hq₀ (by positivity)] at h1
      linarith
    have h2 : ρ ^ N0 * q₀ ≤ ρ ^ N0 * ρ := mul_le_mul_of_nonneg_left hρq.le (by positivity)
    rw [pow_succ]
    linarith
  have e1 : q₀ ^ (1 - 1 / ((N0 : ℝ) + 1)) = (q₀ ^ N0) ^ (1 / ((N0 : ℝ) + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq₀.le]
    congr 1
    field_simp
    ring
  rw [e1, ← Real.mul_rpow (by positivity) hR.le]
  calc (q₀ ^ N0 * R) ^ (1 / ((N0 : ℝ) + 1)) ≤ (ρ ^ (N0 + 1)) ^ (1 / ((N0 : ℝ) + 1)) :=
        Real.rpow_le_rpow (by positivity) hcond (by positivity)
    _ = ρ := by
        have : (1 / ((N0 : ℝ) + 1)) = ((N0 + 1 : ℕ) : ℝ)⁻¹ := by push_cast; ring
        rw [this, Real.pow_rpow_inv_natCast hρ0.le (Nat.succ_ne_zero _)]

theorem solution {𝕜 : Type*} [RCLike 𝕜] (d L : ℕ) (hd : 1 ≤ d) (hL : 1 ≤ L) (ζ β δ A B : ℝ)
    (hζ : 0 < ζ) (hβ : 0 < β) (hδ : 0 < δ) (hA : 0 < A) (hAB : A ≤ B) :
    ∃ ζt βt : ℝ, 0 < ζt ∧ 0 < βt ∧
      ∀ (n : ℕ) (r : Fin n → EuclideanSpace ℝ (Fin d)), IsSeparated r δ →
        ∀ S : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜, S.IsHermitian → DecayBound r ζ β S →
          (∀ v : Fin n × Fin L → 𝕜,
            A * ∑ i, ‖v i‖ ^ 2 ≤ RCLike.re (star v ⬝ᵥ S.mulVec v) ∧
              RCLike.re (star v ⬝ᵥ S.mulVec v) ≤ B * ∑ i, ‖v i‖ ^ 2) →
          DecayBound r ζt βt (invSqrt S) := by
  have hB : 0 < B := lt_of_lt_of_le hA hAB
  have hL0 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hAB0 : 0 < A / B := div_pos hA hB
  have hq₀1 : max (1 - A / B) (1 / 2) < 1 := by
    rw [max_lt_iff]
    constructor
    · linarith
    · norm_num
  have hq₀pos : 0 < max (1 - A / B) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρq : max (1 - A / B) (1 / 2) < (1 + max (1 - A / B) (1 / 2)) / 2 := by linarith
  have hρ1 : (1 + max (1 - A / B) (1 / 2)) / 2 < 1 := by linarith
  have hρ0 : 0 < (1 + max (1 - A / B) (1 / 2)) / 2 := by linarith
  have hζ'0 : 0 < ζ / 2 := by positivity
  have hζ'lt : ζ / 2 < ζ := by linarith
  have hLβB : 0 ≤ (L : ℝ) * β / B := by positivity
  have hβ'0 : 0 < 1 + (L : ℝ) * β / B := by linarith
  have hcD : 0 ≤ cDecay (ζ - ζ / 2) δ d := by
    unfold cDecay
    have : 0 < ζ - ζ / 2 := by linarith
    positivity
  have hLβ'1 : 1 ≤ (L : ℝ) * (1 + (L : ℝ) * β / B) := by nlinarith
  have hR1 : 1 ≤ (L : ℝ) * (1 + (L : ℝ) * β / B) * (1 + cDecay (ζ - ζ / 2) δ d) := by nlinarith
  obtain ⟨θ, hθ0, hθ1, hkey⟩ := choose_theta (max (1 - A / B) (1 / 2))
    ((1 + max (1 - A / B) (1 / 2)) / 2)
    ((L : ℝ) * (1 + (L : ℝ) * β / B) * (1 + cDecay (ζ - ζ / 2) δ d)) hq₀pos hρq (by linarith)
  have hK1 : 1 ≤ ((L : ℝ) * (1 + (L : ℝ) * β / B)) ^ θ := Real.one_le_rpow hLβ'1 hθ0.le
  have hsum := series_summable ((1 + max (1 - A / B) (1 / 2)) / 2) hρ0.le hρ1
  have hSρ0 : 0 ≤ ∑' m, |bc m| * ((1 + max (1 - A / B) (1 / 2)) / 2) ^ m :=
    tsum_nonneg (fun m => by positivity)
  have hsqB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  refine ⟨θ * (ζ / 2), (Real.sqrt B)⁻¹ * ((L : ℝ) * (1 + (L : ℝ) * β / B)) ^ θ *
    (∑' m, |bc m| * ((1 + max (1 - A / B) (1 / 2)) / 2) ^ m + 1), by positivity,
    by positivity, ?_⟩
  intro n r hsep S hS hdec hRay
  have hx : ∀ i, |1 - hS.eigenvalues i / B| ≤ max (1 - A / B) (1 / 2) := by
    intro i
    obtain ⟨h1, h2⟩ := eig_bounds hS A B hRay i
    have h3 : hS.eigenvalues i / B ≤ 1 := (div_le_one hB).mpr h2
    have h4 : A / B ≤ hS.eigenvalues i / B := div_le_div_of_nonneg_right h1 hB.le
    rw [abs_of_nonneg (by linarith)]
    exact le_trans (by linarith) (le_max_left _ _)
  have hlam : ∀ i, 0 < hS.eigenvalues i := fun i => lt_of_lt_of_le hA (eig_bounds hS A B hRay i).1
  have hXdec := X_decay r ζ β B hβ hB S hdec
  have hXq : ∀ (m : ℕ) (a b : Fin n × Fin L),
      ‖((1 - ((B⁻¹ : ℝ) : 𝕜) • S) ^ m) a b‖ ≤ (max (1 - A / B) (1 / 2)) ^ m :=
    fun m a b => X_pow_entry_le hS B _ hq₀pos.le hx m a b
  have hent := X_pow_bound hd hL r δ hδ hsep ζ (ζ / 2) (1 + (L : ℝ) * β / B)
    (max (1 - A / B) (1 / 2)) ((1 + max (1 - A / B) (1 / 2)) / 2) θ hζ hζ'0 hζ'lt hβ'0 hq₀pos
    hθ0 hθ1 hR1 hK1 hkey _ hXdec hXq
  intro I J
  set K := ((L : ℝ) * (1 + (L : ℝ) * β / B)) ^ θ with hK
  set ρ := (1 + max (1 - A / B) (1 / 2)) / 2 with hρ
  set Sρ := ∑' m, |bc m| * ρ ^ m with hSρ
  have hE := (Real.exp_pos (-(θ * (ζ / 2)) * ‖r I - r J‖)).le
  have hentry : ∀ i j, ‖invSqrt S (I, i) (J, j)‖ ≤
      (Real.sqrt B)⁻¹ * K * (Sρ + 1) * Real.exp (-(θ * (ζ / 2)) * ‖r I - r J‖) := by
    intro i j
    have hs := entry_series S hS B _ hB hq₀1 hx hlam (I, i) (J, j)
    rw [← hs.tsum_eq]
    have hg : HasSum (fun m => (Real.sqrt B)⁻¹ * K * Real.exp (-(θ * (ζ / 2)) * ‖r I - r J‖) *
        (|bc m| * ρ ^ m)) ((Real.sqrt B)⁻¹ * K * Real.exp (-(θ * (ζ / 2)) * ‖r I - r J‖) * Sρ) :=
      hsum.hasSum.mul_left _
    have hbound : ‖∑' m, (((Real.sqrt B)⁻¹ * bc m : ℝ) : 𝕜) *
        ((1 - ((B⁻¹ : ℝ) : 𝕜) • S) ^ m) (I, i) (J, j)‖ ≤
        (Real.sqrt B)⁻¹ * K * Real.exp (-(θ * (ζ / 2)) * ‖r I - r J‖) * Sρ := by
      apply tsum_of_norm_bounded hg
      intro m
      rw [norm_mul, RCLike.norm_ofReal, abs_mul, abs_of_pos (inv_pos.mpr hsqB)]
      have h1 := hent m (I, i) (J, j)
      calc (Real.sqrt B)⁻¹ * |bc m| * ‖((1 - ((B⁻¹ : ℝ) : 𝕜) • S) ^ m) (I, i) (J, j)‖
          ≤ (Real.sqrt B)⁻¹ * |bc m| * (K * ρ ^ m * Real.exp (-(θ * (ζ / 2)) * ‖r I - r J‖)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have hc0 : 0 ≤ (Real.sqrt B)⁻¹ * K * Real.exp (-(θ * (ζ / 2)) * ‖r I - r J‖) := by positivity
    calc _ ≤ (Real.sqrt B)⁻¹ * K * Real.exp (-(θ * (ζ / 2)) * ‖r I - r J‖) * Sρ := hbound
      _ ≤ (Real.sqrt B)⁻¹ * K * Real.exp (-(θ * (ζ / 2)) * ‖r I - r J‖) * (Sρ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hc0
      _ = _ := by ring
  have hb := blockFrob_le_of_entry (invSqrt S) I J _ (by positivity) hentry
  calc blockFrob (invSqrt S) I J ≤ (L : ℝ) * ((Real.sqrt B)⁻¹ * K * (Sρ + 1) *
        Real.exp (-(θ * (ζ / 2)) * ‖r I - r J‖)) := hb
    _ = (L : ℝ) * ((Real.sqrt B)⁻¹ * K * (Sρ + 1)) *
        Real.exp (-(θ * (ζ / 2)) * ‖r I - r J‖) := by ring
