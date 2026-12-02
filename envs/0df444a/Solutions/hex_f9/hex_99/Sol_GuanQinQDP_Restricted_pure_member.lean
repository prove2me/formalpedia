-- Prove2me | solution 1 for GuanQinQDP.Restricted.pure_member
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:26:13.521131+00:00
-- url     : https://prove2.me/submissions/8f4f7890-cc42-4875-865f-ec128e7a9c5f

import Definitions.hex_27.hex_66.Def_GuanQinQDP_Restricted_Model

section
open QAlgorithms
open scoped Matrix ComplexOrder

namespace GuanQinQDP.Dev.PureMember

theorem spec {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
  refine ⟨(hH.eigenvectorUnitary : Matrix n n ℂ), ?_, ?_, ?_⟩
  · exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  · exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [Matrix.star_eq_conjTranspose] at this
    exact this

/-- `1 + tK` is PSD for small real `t`. -/
theorem small {l : Type} [Fintype l] [DecidableEq l] (K : Matrix l l ℂ) (hK : K.IsHermitian) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| ≤ ε → ((1 : Matrix l l ℂ) + (t : ℂ) • K).PosSemidef := by
  obtain ⟨U, hU1, hU2, hs⟩ := spec K hK
  set d : l → ℝ := fun i => hK.eigenvalues i with hd
  set S : ℝ := ∑ i, |d i| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨1 / (S + 1), by positivity, fun t ht => ?_⟩
  have h1 : (1 : Matrix l l ℂ) + (t : ℂ) • K =
      U * Matrix.diagonal (fun i => ((1 + t * d i : ℝ) : ℂ)) * Uᴴ := by
    have hdiag : Matrix.diagonal (fun i => ((1 + t * d i : ℝ) : ℂ)) =
        1 + (t : ℂ) • Matrix.diagonal (fun i => ((hK.eigenvalues i : ℝ) : ℂ)) := by
      ext i j
      by_cases h : i = j
      · subst h; simp [hd]
      · simp [h, Matrix.one_apply_ne h]
    rw [hdiag]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2]
    conv_lhs => rw [hs]
  rw [h1]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  have hdi : |d i| ≤ S := Finset.single_le_sum (f := fun i => |d i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have : 0 ≤ 1 + t * d i := by
    have h2 : |t * d i| ≤ 1 / (S + 1) * S := by
      rw [abs_mul]; exact mul_le_mul ht hdi (abs_nonneg _) (by positivity)
    have h3 : 1 / (S + 1) * S < 1 := by
      rw [one_div, inv_mul_lt_iff₀ (by positivity)]; linarith
    have := neg_abs_le (t * d i)
    linarith
  have h4 : (0:ℂ) ≤ ((1 + t * d i : ℝ) : ℂ) := Complex.zero_le_real.mpr this
  simpa using h4


theorem sub_sum {n : Type} [Fintype n] (d : n → ℝ) (f : n → ℂ) (hf : ∀ k, d k = 0 → f k = 0) :
    ∑ k : {k : n // d k ≠ 0}, f k.1 = ∑ k, f k := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun k => d k ≠ 0) (by simp) f]
  rw [Finset.sum_filter_of_ne]
  intro k _ hk
  intro h
  exact hk (hf k (by simpa using h))

/-- A rank factorization of a PSD matrix. -/
theorem fact {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) :
    ∃ (l : Type) (_ : Fintype l) (_ : DecidableEq l) (W : Matrix n l ℂ),
      ρ = W * Wᴴ ∧ (∀ K : Matrix l l ℂ, W * K * Wᴴ = 0 → K = 0) ∧
      (Fintype.card l = 1 → ∃ ψ : EuclideanSpace ℂ n, ρ = pureDensity ψ) ∧
      (Fintype.card l = 0 → ρ = 0) := by
  classical
  obtain ⟨U, hU1, hU2, hs⟩ := spec ρ hρ.isHermitian
  set d : n → ℝ := fun i => hρ.isHermitian.eigenvalues i with hd
  have hd0 : ∀ i, 0 ≤ d i := fun i => hρ.eigenvalues_nonneg i
  let l := {k : n // d k ≠ 0}
  let W : Matrix n l ℂ := Matrix.of fun a k => U a k.1 * ((Real.sqrt (d k.1) : ℝ) : ℂ)
  have hsq : ∀ k, ((Real.sqrt (d k) : ℝ) : ℂ) * ((Real.sqrt (d k) : ℝ) : ℂ) = (d k : ℂ) := by
    intro k
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd0 k)]
  have hW : ρ = W * Wᴴ := by
    ext a b
    have h1 : ρ a b = ∑ k, U a k * (d k : ℂ) * star (U b k) := by
      conv_lhs => rw [hs]
      simp [Matrix.mul_apply, Matrix.diagonal, Matrix.conjTranspose_apply, hd,
        Finset.sum_ite_eq, mul_comm, mul_left_comm]
    rw [h1]
    simp only [Matrix.mul_apply, W, Matrix.of_apply, Matrix.conjTranspose_apply]
    have h2 : ∀ k : l, U a k.1 * ((Real.sqrt (d k.1) : ℝ) : ℂ) * star (U b k.1 * ((Real.sqrt (d k.1) : ℝ) : ℂ))
        = U a k.1 * (d k.1 : ℂ) * star (U b k.1) := by
      intro k
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [← hsq k.1]; ring
    simp only [h2]
    exact (sub_sum d (fun k => U a k * (d k : ℂ) * star (U b k)) (fun k hk => by simp [hk])).symm
  have hWW : Wᴴ * W = Matrix.diagonal (fun k : l => (d k.1 : ℂ)) := by
    ext j k
    have h1 := congr_fun (congr_fun hU1 j.1) k.1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1 ⊢
    simp only [W, Matrix.of_apply, Matrix.diagonal_apply]
    have h3 : ∀ x, star (U x j.1 * ((Real.sqrt (d j.1) : ℝ) : ℂ)) * (U x k.1 * ((Real.sqrt (d k.1) : ℝ) : ℂ))
        = (((Real.sqrt (d j.1) : ℝ) : ℂ) * ((Real.sqrt (d k.1) : ℝ) : ℂ)) * (star (U x j.1) * U x k.1) := by
      intro x
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    simp only [h3, ← Finset.mul_sum, h1]
    by_cases h : j = k
    · subst h; simp [hsq]
    · have : j.1 ≠ k.1 := fun e => h (Subtype.ext e)
      simp [h, this]
  refine ⟨l, inferInstance, inferInstance, W, hW, ?_, ?_, ?_⟩
  · intro K hK
    have h0 : (Wᴴ * W) * K * (Wᴴ * W) = 0 := by
      calc (Wᴴ * W) * K * (Wᴴ * W) = Wᴴ * (W * K * Wᴴ) * W := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hK]; simp
    rw [hWW] at h0
    ext i j
    have := congr_fun (congr_fun h0 i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    simp only [Matrix.zero_apply] at this
    have hi : (d i.1 : ℂ) ≠ 0 := by exact_mod_cast i.2
    have hj : (d j.1 : ℂ) ≠ 0 := by exact_mod_cast j.2
    simpa [hi, hj] using this
  · intro hc
    obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp hc
    refine ⟨WithLp.toLp 2 (fun a => W a x), ?_⟩
    ext a b
    rw [hW]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureDensity, Matrix.of_apply]
    rw [Fintype.sum_eq_single x (fun y hy => absurd (hx y) hy)]
    rfl
  · intro hc
    haveI : IsEmpty l := Fintype.card_eq_zero_iff.mp hc
    rw [hW]
    ext a b
    simp [Matrix.mul_apply]


open GuanQinQDP.Restricted

theorem tl_trace {R : Type} [Fintype R] (X : Matrix (Qubit × R) (Qubit × R) ℂ) :
    (traceLeft X).trace = X.trace := by
  simp only [traceLeft, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem tl_conj {R : Type} [Fintype R] (X : Matrix (Qubit × R) (Qubit × R) ℂ) :
    traceLeft Xᴴ = (traceLeft X)ᴴ := by
  ext a b
  simp [traceLeft, Matrix.conjTranspose_apply]

theorem tl_add {R : Type} [Fintype R] (X Y : Matrix (Qubit × R) (Qubit × R) ℂ) :
    traceLeft (X + Y) = traceLeft X + traceLeft Y := by
  ext a b
  simp [traceLeft, Finset.sum_add_distrib]

theorem tl_smul {R : Type} [Fintype R] (c : ℂ) (X : Matrix (Qubit × R) (Qubit × R) ℂ) :
    traceLeft (c • X) = c • traceLeft X := by
  ext a b
  simp only [traceLeft, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [Finset.mul_sum]

/-- Conjugation by `W` as a linear map. -/
def cj {n l : Type} [Fintype n] [Fintype l] (W : Matrix n l ℂ) :
    Matrix l l ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun K := W * K * Wᴴ
  map_add' K K' := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c K := by simp

/-- `traceLeft` as a linear map. -/
def tlL {R : Type} [Fintype R] : Matrix (Qubit × R) (Qubit × R) ℂ →ₗ[ℂ] Matrix R R ℂ where
  toFun := traceLeft
  map_add' := tl_add
  map_smul' c X := by simpa using tl_smul c X

theorem kernel_herm {R : Type} [Fintype R] [DecidableEq R] (hR : Fintype.card R ≤ 2)
    {l l' : Type} [Fintype l] [DecidableEq l] [Fintype l'] [DecidableEq l']
    (hl : 2 ≤ Fintype.card l) (hl' : 2 ≤ Fintype.card l')
    (W : Matrix (Qubit × R) l ℂ) (W' : Matrix (Qubit × R) l' ℂ) :
    ∃ K : Matrix l l ℂ, ∃ K' : Matrix l' l' ℂ, K.IsHermitian ∧ K'.IsHermitian ∧ (K ≠ 0 ∨ K' ≠ 0) ∧
      traceLeft (W * K * Wᴴ) = traceLeft (W' * K' * W'ᴴ) ∧ (W' * K' * W'ᴴ).trace = 0 := by
  let Λ : (Matrix l l ℂ × Matrix l' l' ℂ) →ₗ[ℂ] (Matrix R R ℂ × ℂ) :=
    LinearMap.prod
      ((tlL.comp (cj W)).comp (LinearMap.fst ℂ _ _) - (tlL.comp (cj W')).comp (LinearMap.snd ℂ _ _))
      (((Matrix.traceLinearMap (Qubit × R) ℂ ℂ).comp (cj W')).comp (LinearMap.snd ℂ _ _))
  have hΛ : ∀ K K', Λ (K, K') = (traceLeft (W * K * Wᴴ) - traceLeft (W' * K' * W'ᴴ),
      (W' * K' * W'ᴴ).trace) := fun K K' => rfl
  have hdim : Module.finrank ℂ (Matrix R R ℂ × ℂ) < Module.finrank ℂ (Matrix l l ℂ × Matrix l' l' ℂ) := by
    simp only [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self]
    nlinarith
  obtain ⟨x, hxk, hx0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := Λ) hdim)
  have hstar : ∀ y : Matrix l l ℂ × Matrix l' l' ℂ, y ∈ LinearMap.ker Λ → (y.1ᴴ, y.2ᴴ) ∈ LinearMap.ker Λ := by
    intro y hy
    obtain ⟨K, K'⟩ := y
    rw [LinearMap.mem_ker, hΛ] at hy ⊢
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.mp hy
    have e1 : W * Kᴴ * Wᴴ = (W * K * Wᴴ)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have e2 : W' * K'ᴴ * W'ᴴ = (W' * K' * W'ᴴ)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    refine Prod.mk_eq_zero.mpr ⟨?_, ?_⟩
    · show traceLeft (W * Kᴴ * Wᴴ) - traceLeft (W' * K'ᴴ * W'ᴴ) = 0
      rw [e1, e2, tl_conj, tl_conj, ← Matrix.conjTranspose_sub]
      change (traceLeft (W * K * Wᴴ) - traceLeft (W' * K' * W'ᴴ)) = 0 at h1
      rw [h1, Matrix.conjTranspose_zero]
    · show (W' * K'ᴴ * W'ᴴ).trace = 0
      rw [e2, Matrix.trace_conjTranspose]
      change (W' * K' * W'ᴴ).trace = 0 at h2
      rw [h2, star_zero]
  have fin : ∀ y : Matrix l l ℂ × Matrix l' l' ℂ, y ∈ LinearMap.ker Λ → y.1.IsHermitian →
      y.2.IsHermitian → y ≠ 0 → ∃ K : Matrix l l ℂ, ∃ K' : Matrix l' l' ℂ, K.IsHermitian ∧ K'.IsHermitian ∧
        (K ≠ 0 ∨ K' ≠ 0) ∧ traceLeft (W * K * Wᴴ) = traceLeft (W' * K' * W'ᴴ) ∧
        (W' * K' * W'ᴴ).trace = 0 := by
    intro y hy h1 h2 h3
    obtain ⟨K, K'⟩ := y
    rw [LinearMap.mem_ker, hΛ] at hy
    obtain ⟨e1, e2⟩ := Prod.mk_eq_zero.mp hy
    refine ⟨K, K', h1, h2, ?_, sub_eq_zero.mp e1, e2⟩
    by_contra hc
    push_neg at hc
    exact h3 (Prod.ext hc.1 hc.2)
  have hxs := hstar x hxk
  by_cases hs : x + (x.1ᴴ, x.2ᴴ) = 0
  · refine fin (Complex.I • (x - (x.1ᴴ, x.2ᴴ))) ?_ ?_ ?_ ?_
    · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hxk hxs)
    · ext i j
      simp [Matrix.conjTranspose_apply]
      ring
    · ext i j
      simp [Matrix.conjTranspose_apply]
      ring
    · intro h0
      apply hx0
      have h1 : x - (x.1ᴴ, x.2ᴴ) = 0 := by
        rcases smul_eq_zero.mp h0 with h | h
        · exact absurd h Complex.I_ne_zero
        · exact h
      have : (2 : ℂ) • x = 0 := by
        calc (2 : ℂ) • x = (x + (x.1ᴴ, x.2ᴴ)) + (x - (x.1ᴴ, x.2ᴴ)) := by module
          _ = 0 := by rw [hs, h1]; simp
      rcases smul_eq_zero.mp this with h | h
      · norm_num at h
      · exact h
  · refine fin (x + (x.1ᴴ, x.2ᴴ)) ?_ ?_ ?_ hs
    · exact Submodule.add_mem _ hxk hxs
    · ext i j
      simp [Matrix.conjTranspose_apply]
      ring
    · ext i j
      simp [Matrix.conjTranspose_apply]
      ring


theorem two_le_card {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (hρ : IsDensityMatrix ρ)
    (hn : ¬ ∃ ψ : EuclideanSpace ℂ n, ρ = pureDensity ψ) :
    ∃ (l : Type) (_ : Fintype l) (_ : DecidableEq l) (W : Matrix n l ℂ),
      ρ = W * Wᴴ ∧ (∀ K : Matrix l l ℂ, W * K * Wᴴ = 0 → K = 0) ∧ 2 ≤ Fintype.card l := by
  obtain ⟨l, _, _, W, h1, h2, h3, h4⟩ := fact ρ hρ.1
  refine ⟨l, inferInstance, inferInstance, W, h1, h2, ?_⟩
  by_contra hc
  push_neg at hc
  have hc2 : Fintype.card l = 0 ∨ Fintype.card l = 1 := by omega
  rcases hc2 with hk | hk
  · have := h4 hk
    have h5 := hρ.2
    rw [this] at h5
    simp at h5
  · exact hn (h3 hk)

theorem perturb {R : Type} [Fintype R] [DecidableEq R] (hR : Fintype.card R ≤ 2)
    (ρ σ : Matrix (Qubit × R) (Qubit × R) ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hm : traceLeft ρ = traceLeft σ)
    (hnρ : ¬ ∃ ψ : EuclideanSpace ℂ (Qubit × R), ρ = pureDensity ψ)
    (hnσ : ¬ ∃ ψ : EuclideanSpace ℂ (Qubit × R), σ = pureDensity ψ) :
    ∃ Hρ Hσ : Matrix (Qubit × R) (Qubit × R) ℂ, (Hρ ≠ 0 ∨ Hσ ≠ 0) ∧ Hρ.trace = 0 ∧ Hσ.trace = 0 ∧
      traceLeft Hρ = traceLeft Hσ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| ≤ ε →
        (ρ + (t : ℂ) • Hρ).PosSemidef ∧ (σ + (t : ℂ) • Hσ).PosSemidef := by
  obtain ⟨l, _, _, W, hW, hWi, hl⟩ := two_le_card ρ hρ hnρ
  obtain ⟨l', _, _, W', hW', hWi', hl'⟩ := two_le_card σ hσ hnσ
  obtain ⟨K, K', hK, hK', hne, hmar, htr⟩ := kernel_herm hR hl hl' W W'
  have hHρ : (W * K * Wᴴ).trace = 0 := by
    rw [← tl_trace, hmar, tl_trace, htr]
  refine ⟨W * K * Wᴴ, W' * K' * W'ᴴ, ?_, hHρ, htr, hmar, ?_⟩
  · by_contra hc
    push_neg at hc
    rcases hne with h | h
    · exact h (hWi K hc.1)
    · exact h (hWi' K' hc.2)
  · obtain ⟨e1, he1, h1⟩ := small K hK
    obtain ⟨e2, he2, h2⟩ := small K' hK'
    refine ⟨min e1 e2, lt_min he1 he2, fun t ht => ⟨?_, ?_⟩⟩
    · have : ρ + (t : ℂ) • (W * K * Wᴴ) = W * ((1 : Matrix l l ℂ) + (t : ℂ) • K) * Wᴴ := by
        conv_lhs => rw [hW]
        simp [Matrix.mul_add, Matrix.add_mul]
      rw [this]
      exact (h1 t (ht.trans (min_le_left _ _))).mul_mul_conjTranspose_same W
    · have : σ + (t : ℂ) • (W' * K' * W'ᴴ) = W' * ((1 : Matrix l' l' ℂ) + (t : ℂ) • K') * W'ᴴ := by
        conv_lhs => rw [hW']
        simp [Matrix.mul_add, Matrix.add_mul]
      rw [this]
      exact (h2 t (ht.trans (min_le_right _ _))).mul_mul_conjTranspose_same W'


theorem entry_le {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (hρ : IsDensityMatrix ρ)
    (a b : n) : ‖ρ a b‖ ≤ 1 := by
  obtain ⟨l, _, _, W, hW, -⟩ := fact ρ hρ.1
  have hr : ∀ a, (ρ a a).re = ∑ k, ‖W a k‖ ^ 2 := by
    intro a
    rw [hW]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have hr0 : ∀ a, 0 ≤ ∑ k, ‖W a k‖ ^ 2 := fun a => Finset.sum_nonneg fun k _ => by positivity
  have hrle : ∀ a, ∑ k, ‖W a k‖ ^ 2 ≤ 1 := by
    intro a
    have h1 : (1 : ℝ) = ∑ a, (ρ a a).re := by
      have := congrArg Complex.re hρ.2
      simpa [Matrix.trace, Complex.re_sum] using this.symm
    rw [h1]
    calc ∑ k, ‖W a k‖ ^ 2 = (ρ a a).re := (hr a).symm
      _ ≤ ∑ a, (ρ a a).re := Finset.single_le_sum (f := fun a => (ρ a a).re)
          (fun j _ => by rw [hr]; exact hr0 j) (Finset.mem_univ a)
  have : ρ a b = ∑ k, W a k * star (W b k) := by
    rw [hW]; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [this]
  calc ‖∑ k, W a k * star (W b k)‖ ≤ ∑ k, ‖W a k * star (W b k)‖ := norm_sum_le _ _
    _ ≤ ∑ k, ((‖W a k‖ ^ 2 + ‖W b k‖ ^ 2) / 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, norm_star]
        nlinarith [sq_nonneg (‖W a k‖ - ‖W b k‖)]
    _ = ((∑ k, ‖W a k‖ ^ 2) + ∑ k, ‖W b k‖ ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ 1 := by linarith [hrle a, hrle b]

theorem isClosed_psd {n : Type} [Fintype n] [DecidableEq n] :
    IsClosed {ρ : Matrix n n ℂ | ρ.PosSemidef} := by
  have : {ρ : Matrix n n ℂ | ρ.PosSemidef} =
      {ρ : Matrix n n ℂ | ρᴴ = ρ} ∩ ⋂ x : n → ℂ, {ρ : Matrix n n ℂ | 0 ≤ star x ⬝ᵥ (ρ *ᵥ x)} := by
    ext ρ
    simp [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
  rw [this]
  refine IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop)


section Main

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The feasible set of the equal-marginal program. -/
def Feas (R : Type) [Fintype R] : Set (Matrix (Qubit × R) (Qubit × R) ℂ × Matrix (Qubit × R) (Qubit × R) ℂ) :=
  {p | IsDensityMatrix p.1 ∧ IsDensityMatrix p.2 ∧ traceLeft p.1 = traceLeft p.2}


theorem tl_cont : Continuous (fun X : Matrix (Qubit × R) (Qubit × R) ℂ => traceLeft X) := by
  unfold traceLeft
  fun_prop

theorem feas_closed : IsClosed (Feas R) := by
  have : Feas R = ((Prod.fst ⁻¹' {ρ : Matrix (Qubit × R) (Qubit × R) ℂ | ρ.PosSemidef}) ∩
      (Prod.snd ⁻¹' {ρ : Matrix (Qubit × R) (Qubit × R) ℂ | ρ.PosSemidef})) ∩
      (({p | p.1.trace = 1} ∩ {p | p.2.trace = 1}) ∩ {p | traceLeft p.1 = traceLeft p.2}) := by
    ext p
    simp only [Feas, IsDensityMatrix, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]
    tauto
  rw [this]
  refine IsClosed.inter (IsClosed.inter (isClosed_psd.preimage continuous_fst)
    (isClosed_psd.preimage continuous_snd)) (IsClosed.inter (IsClosed.inter ?_ ?_) ?_)
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (tl_cont.comp continuous_fst) (tl_cont.comp continuous_snd)

theorem feas_compact : IsCompact (Feas R) := by
  classical
  have hbox : IsCompact ((Set.univ.pi fun a : Qubit × R => Set.univ.pi fun b : Qubit × R =>
      Metric.closedBall (0 : ℂ) 1) ×ˢ (Set.univ.pi fun a : Qubit × R => Set.univ.pi fun b : Qubit × R =>
      Metric.closedBall (0 : ℂ) 1)) :=
    IsCompact.prod (isCompact_univ_pi fun a => isCompact_univ_pi fun b => isCompact_closedBall _ _)
      (isCompact_univ_pi fun a => isCompact_univ_pi fun b => isCompact_closedBall _ _)
  refine hbox.of_isClosed_subset feas_closed ?_
  intro p hp
  refine ⟨fun a _ b _ => ?_, fun a _ b _ => ?_⟩
  · simpa using entry_le p.1 hp.1 a b
  · simpa using entry_le p.2 hp.2.1 a b

theorem feas_nonempty [Nonempty R] : (Feas R).Nonempty := by
  have hc : (0 : ℝ) < Fintype.card (Qubit × R) := by
    exact_mod_cast Fintype.card_pos
  have hP : ((1 : ℝ) / Fintype.card (Qubit × R)) • (1 : Matrix (Qubit × R) (Qubit × R) ℂ) |>.PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity)
  have hT : (((1 : ℝ) / Fintype.card (Qubit × R)) • (1 : Matrix (Qubit × R) (Qubit × R) ℂ)).trace = 1 := by
    rw [Matrix.trace_smul, Matrix.trace_one, Complex.real_smul]
    simp
    field_simp
  exact ⟨(_, _), ⟨hP, hT⟩, ⟨hP, hT⟩, rfl⟩

theorem pv_cont (B : Matrix (Qubit × R) (Qubit × R) ℂ) (γ : ℝ) :
    Continuous (fun p : Matrix (Qubit × R) (Qubit × R) ℂ × Matrix (Qubit × R) (Qubit × R) ℂ =>
      pairValue B p.1 p.2 γ) := by
  unfold pairValue
  fun_prop

theorem pv_lin (B ρ σ H1 H2 : Matrix (Qubit × R) (Qubit × R) ℂ) (γ t : ℝ) :
    pairValue B (ρ + (t : ℂ) • H1) (σ + (t : ℂ) • H2) γ =
      pairValue B ρ σ γ + t * pairValue B H1 H2 γ := by
  simp only [pairValue, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, Complex.add_re, Complex.sub_re, smul_eq_mul]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

end Main

end GuanQinQDP.Dev.PureMember
namespace GuanQinQDP.Restricted

open GuanQinQDP.Dev.PureMember

theorem chk_pure_member {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
    (hR : Fintype.card R ≤ 2) (γ : ℝ) (hγ : 1 ≤ γ)
    (B : Matrix (Qubit × R) (Qubit × R) ℂ) (hB : B.IsHermitian) :
    ∃ ρ σ : Matrix (Qubit × R) (Qubit × R) ℂ,
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ traceLeft ρ = traceLeft σ ∧
      ((∃ ψ : EuclideanSpace ℂ (Qubit × R), ρ = pureDensity ψ) ∨
        (∃ ψ : EuclideanSpace ℂ (Qubit × R), σ = pureDensity ψ)) ∧
      ∀ ρ' σ' : Matrix (Qubit × R) (Qubit × R) ℂ,
        IsDensityMatrix ρ' → IsDensityMatrix σ' → traceLeft ρ' = traceLeft σ' →
          pairValue B ρ' σ' γ ≤ pairValue B ρ σ γ := by
  classical
  obtain ⟨p0, hp0, hmax⟩ := (feas_compact (R := R)).exists_isMaxOn feas_nonempty
    (pv_cont B γ).continuousOn
  have hmax' : ∀ q ∈ Feas R, pairValue B q.1 q.2 γ ≤ pairValue B p0.1 p0.2 γ := fun q hq => hmax hq
  let Bs : Set (Matrix (Qubit × R) (Qubit × R) ℂ × Matrix (Qubit × R) (Qubit × R) ℂ) :=
    {p | p ∈ Feas R ∧ ∀ q ∈ Feas R, pairValue B q.1 q.2 γ ≤ pairValue B p.1 p.2 γ}
  have hBclosed : IsClosed Bs := by
    have : Bs = Feas R ∩ ⋂ q ∈ Feas R, {p | pairValue B q.1 q.2 γ ≤ pairValue B p.1 p.2 γ} := by
      ext p; simp [Bs]
    rw [this]
    exact feas_closed.inter (isClosed_biInter fun q _ => isClosed_le continuous_const (pv_cont B γ))
  have hBcomp : IsCompact Bs := feas_compact.of_isClosed_subset hBclosed (fun p hp => hp.1)
  haveI hlc : LocallyConvexSpace ℝ (Matrix (Qubit × R) (Qubit × R) ℂ) :=
    inferInstanceAs (LocallyConvexSpace ℝ ((Qubit × R) → (Qubit × R) → ℂ))
  obtain ⟨p, hpext⟩ := hBcomp.extremePoints_nonempty ⟨p0, hp0, hmax'⟩
  obtain ⟨hpB, hpx⟩ := mem_extremePoints.1 hpext
  obtain ⟨hpF, hpopt⟩ := hpB
  refine ⟨p.1, p.2, hpF.1, hpF.2.1, hpF.2.2, ?_,
    fun ρ' σ' h1 h2 h3 => hpopt (ρ', σ') ⟨h1, h2, h3⟩⟩
  by_contra hcon
  obtain ⟨hn1, hn2⟩ := not_or.mp hcon
  obtain ⟨H1, H2, hne, htr1, htr2, hmar, ε, hε, hpsd⟩ :=
    perturb hR p.1 p.2 hpF.1 hpF.2.1 hpF.2.2 hn1 hn2
  have hfeas : ∀ t : ℝ, |t| ≤ ε → (p.1 + (t : ℂ) • H1, p.2 + (t : ℂ) • H2) ∈ Feas R := by
    intro t ht
    obtain ⟨a, b⟩ := hpsd t ht
    refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩, ?_⟩
    · simp [Matrix.trace_add, Matrix.trace_smul, hpF.1.2, htr1]
    · simp [Matrix.trace_add, Matrix.trace_smul, hpF.2.1.2, htr2]
    · simp only [tl_add, tl_smul, hpF.2.2, hmar]
  have hyp := hfeas ε (by rw [abs_of_pos hε])
  have hym := hfeas (-ε) (by rw [abs_neg, abs_of_pos hε])
  have h1 := hpopt _ hyp
  have h2 := hpopt _ hym
  simp only [pv_lin] at h1 h2
  have hv : pairValue B H1 H2 γ = 0 := by
    push_cast at h1 h2
    nlinarith
  have hyB : (p.1 + (ε : ℂ) • H1, p.2 + (ε : ℂ) • H2) ∈ Bs := by
    refine ⟨hyp, fun q hq => ?_⟩
    simp only [pv_lin, hv, mul_zero, add_zero]
    exact hpopt q hq
  have hymB : (p.1 + ((-ε : ℝ) : ℂ) • H1, p.2 + ((-ε : ℝ) : ℂ) • H2) ∈ Bs := by
    refine ⟨hym, fun q hq => ?_⟩
    simp only [pv_lin, hv, mul_zero, add_zero]
    exact hpopt q hq
  have hseg : p ∈ openSegment ℝ (p.1 + (ε : ℂ) • H1, p.2 + (ε : ℂ) • H2)
      (p.1 + ((-ε : ℝ) : ℂ) • H1, p.2 + ((-ε : ℝ) : ℂ) • H2) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    refine Prod.ext ?_ ?_
    · ext i j
      simp [Complex.real_smul]
      ring
    · ext i j
      simp [Complex.real_smul]
      ring
  obtain ⟨hy1, -⟩ := hpx _ hyB _ hymB hseg
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  obtain ⟨e1, e2⟩ := Prod.mk.inj hy1
  have z1 : H1 = 0 := by
    have : (ε : ℂ) • H1 = 0 := by simpa using e1
    exact (smul_eq_zero.mp this).resolve_left hε'
  have z2 : H2 = 0 := by
    have : (ε : ℂ) • H2 = 0 := by simpa using e2
    exact (smul_eq_zero.mp this).resolve_left hε'
  rcases hne with h | h
  · exact h z1
  · exact h z2

end GuanQinQDP.Restricted
end

theorem solution : type_of% @GuanQinQDP.Restricted.chk_pure_member := @GuanQinQDP.Restricted.chk_pure_member
