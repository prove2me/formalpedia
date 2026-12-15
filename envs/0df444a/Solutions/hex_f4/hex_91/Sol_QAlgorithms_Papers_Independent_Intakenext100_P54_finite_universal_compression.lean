-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P54.finite_universal_compression
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:06:18.962855+00:00
-- url     : https://prove2.me/submissions/c58bb9a0-f0a2-4519-9b96-281b45db3b84

import Definitions.hex_f5.hex_bb.Def_QAlgorithms_Papers_Independent_Intakenext100_P54
import Mathlib.Tactic
noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54 Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
namespace VisibleCompression
private def column {D : ℕ} (x : EuclideanSpace ℂ (Fin D)) : Matrix (Fin D) (Fin 1) ℂ :=
  fun i _ => x i

private lemma column_gram {D : ℕ} (x y : EuclideanSpace ℂ (Fin D)) (i j : Fin 1) :
    ((column x)ᴴ * column y) i j = inner ℂ x y := by
  simp [Matrix.mul_apply, PiLp.inner_apply, RCLike.inner_apply, column, mul_comm]

private lemma pure_column {D : ℕ} (x : EuclideanSpace ℂ (Fin D)) :
    pureDensity x = column x * (column x)ᴴ := by
  ext i j
  simp [pureDensity, column, Matrix.mul_apply]


private def inc {S D : ℕ} (e : Fin S ↪ Fin D) : Matrix (Fin D) (Fin S) ℂ :=
  fun i j => if i = e j then 1 else 0

private def cut {S D : ℕ} (e : Fin S ↪ Fin D) (x : EuclideanSpace ℂ (Fin D)) :
    EuclideanSpace ℂ (Fin S) := WithLp.toLp 2 (fun j => x (e j))

private theorem gram {S D : ℕ} (e : Fin S ↪ Fin D) : (inc e)ᴴ * inc e = 1 := by
  ext i j
  simp [inc, Matrix.mul_apply, Matrix.conjTranspose_apply, apply_ite, Matrix.one_apply,
    eq_comm]

private theorem channel {S D : ℕ} (e : Fin S ↪ Fin D) : IsChannel (conjSuperop (inc e)) :=
  ⟨1, fun _ => inc e, by simp [IsKrausFamily, gram], fun _ => by simp [conjSuperop, krausApply]⟩

private theorem restrict_col {S D : ℕ} (e : Fin S ↪ Fin D) (x : EuclideanSpace ℂ (Fin D)) :
    (inc e)ᴴ * column x = column (cut e x) := by
  ext i j
  simp [inc, cut, column, Matrix.mul_apply, conjTranspose_apply, apply_ite, ite_mul]

private theorem overlap {S D : ℕ} (e : Fin S ↪ Fin D) (x : EuclideanSpace ℂ (Fin D))
    (z : EuclideanSpace ℂ (Fin S)) :
    (pureDensity x * conjSuperop (inc e) (pureDensity z)).trace =
    inner ℂ (cut e x) z * inner ℂ z (cut e x) := by
  let X := column x
  let Z := column z
  let A := inc e
  let Y := A * Z
  have hy : conjSuperop A (pureDensity z) = Y * Yᴴ := by
    rw [conjSuperop, pure_column, show Y = A * Z from rfl, conjTranspose_mul]
    simp only [Matrix.mul_assoc, Z]
  have hg : Yᴴ * X = Zᴴ * column (cut e x) := by
    rw [show Y = A*Z from rfl, conjTranspose_mul, Matrix.mul_assoc, show Aᴴ * X = _ from restrict_col e x]
  have hg' : Xᴴ * Y = (column (cut e x))ᴴ * Z := by
    simpa using congrArg Matrix.conjTranspose hg
  rw [show inc e = A from rfl, hy, pure_column]
  change ((X * Xᴴ) * (Y * Yᴴ)).trace = _
  rw [Matrix.mul_assoc, trace_mul_comm X _, ← Matrix.mul_assoc Xᴴ, Matrix.mul_assoc (Xᴴ * Y),
    hg, hg', Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_one]
  exact congrArg₂ (· * ·) (column_gram _ _ _ _) (column_gram _ _ _ _)

/-- Among K disjoint blocks of D-S coordinates, one loses at most a 1/K share of the norm square. -/
theorem supports (D S K : ℕ) (hS : S ≤ D) (hK : 1 < K) (hpack : K*(D-S) ≤ D) :
    ∃ e : Fin K → Fin S ↪ Fin D, ∀ x : RSPVector (Fin D),
      ∃ k, 1 - (K:ℝ)⁻¹ ≤ ‖cut (e k) x.val‖^2 := by
  classical
  let f : Fin K × Fin (D-S) ↪ Fin D := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hpack)
  let g (k : Fin K) : Fin (D-S) ↪ Fin D := ⟨fun i => f (k,i), fun _ _ h => (Prod.mk.inj (f.injective h)).2⟩
  let del (k : Fin K) := Finset.univ.map (g k)
  let keep (k : Fin K) := (del k)ᶜ
  have hcard (k) : Fintype.card (keep k) = S := by
    rw [Fintype.card_coe, Finset.card_compl, show (del k).card = D-S by simp [del], Fintype.card_fin]; omega
  let b (k : Fin K) := (Fintype.equivFinOfCardEq (hcard k)).symm
  let e (k : Fin K) := (b k).toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨e,?_⟩
  intro x
  let w (i : Fin D) := ‖x.val i‖^2
  have total : ∑ i, w i = 1 := by
    change ∑ i, ‖x.val i‖ ^ 2 = 1
    rw [← PiLp.norm_sq_eq_of_L2, x.property]; norm_num
  have bound : ∑ k, ∑ i ∈ del k, w i ≤ 1 := by
    calc
      _ = ∑ p ∈ Finset.univ.map f, w p := by simp [del, Finset.sum_map, Fintype.sum_prod_type, g]; rfl
      _ ≤ ∑ i, w i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = _ := total
  have low : ∃ k, ∑ i ∈ del k, w i ≤ (K:ℝ)⁻¹ := by
    by_contra! h
    have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => h k)
    have hk : (K:ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
    simp [nsmul_eq_mul, hk] at hlt
    linarith
  obtain ⟨k,hk⟩ := low
  refine ⟨k,?_⟩
  have hnorm : ‖cut (e k) x.val‖^2 = ∑ i ∈ keep k, w i := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact ((b k).sum_comp (fun i => w i.val)).trans (Finset.sum_coe_sort (keep k) w)
  have hh := (del k).sum_add_sum_compl w
  change _ + ∑ i ∈ keep k, w i = _ at hh
  linarith


theorem restricted_code {D S K : ℕ} (hS : 0 < S) (hSD : S ≤ D) (hK : 1 < K)
    (hpack : K*(D-S) ≤ D) :
    ∃ P : VisibleCode D, P.S = S ∧ P.K = K ∧ ∀ x : RSPVector (Fin D),
      1-(K:ℝ)⁻¹ ≤ (pureDensity x.val * P.output x).trace.re := by
  classical
  obtain ⟨e,he⟩ := supports D S K hSD hK hpack
  choose label hlabel using he
  let v (x : RSPVector (Fin D)) := cut (e (label x)) x.val
  have hk : (1:ℝ) < K := by exact_mod_cast hK
  have hgap : (0:ℝ) < 1-(K:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hk)
  have hn (x) : 0 < ‖v x‖ := by
    have h : 0 < ‖v x‖^2 := hgap.trans_le (hlabel x)
    exact lt_of_le_of_ne (norm_nonneg _) (fun eq => by rw [← eq] at h; norm_num at h)
  let q (x : RSPVector (Fin D)) : RSPVector (Fin S) :=
    ⟨((‖v x‖ : ℂ)⁻¹) • v x, by simp [norm_smul, (hn x).ne']⟩
  let P : VisibleCode D :=
    { S := S, Spos := hS, K := K, Kpos := by omega
      quantum := q, message := label, decoder := fun k => conjSuperop (inc (e k))
      channel := fun k => channel (e k) }
  refine ⟨P,rfl,rfl,?_⟩
  intro x
  change _ ≤ (pureDensity x.val * conjSuperop _ (pureDensity (q x).val)).trace.re
  rw [overlap]
  change _ ≤ (inner ℂ (v x) (((‖v x‖ : ℂ)⁻¹) • v x) * inner ℂ (((‖v x‖ : ℂ)⁻¹) • v x) (v x)).re
  have hh : (‖v x‖ : ℂ) ≠ 0 := by exact_mod_cast (hn x).ne'
  simp only [inner_smul_right, inner_smul_left, inner_self_eq_norm_sq_to_K,
    map_inv₀, Complex.conj_ofReal]
  have scalar : (‖v x‖ : ℂ)⁻¹ * (‖v x‖ : ℂ)^2 = ‖v x‖ := by field_simp
  change _ ≤ (((‖v x‖ : ℂ)⁻¹ * (‖v x‖ : ℂ)^2) * ((‖v x‖ : ℂ)⁻¹ * (‖v x‖ : ℂ)^2)).re
  rw [scalar, ← sq, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact hlabel x
end VisibleCompression

theorem solution (D : ℕ) (hD : 0 < D) (eps : ℝ) (heps : 0 < eps) (hepsOne : eps ≤ 1) :
    ∃ P : VisibleCode D, P.S = ⌈(1 - eps / 2) * D⌉₊ ∧
      Real.logb 2 P.K ≤ (⌈eps⁻¹⌉₊ : ℝ) ∧
      ∀ psi : RSPVector (Fin D), (1 - eps) ^ 2 ≤
        (pureDensity psi.val * P.output psi).trace.re := by
  let S := ⌈(1-eps/2)*D⌉₊
  let K := ⌊eps⁻¹⌋₊+1
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hs : S ≤ D := Nat.ceil_le.mpr (by nlinarith [mul_pos heps hd])
  have hs' : 0 < S := Nat.ceil_pos.mpr (mul_pos (by linarith) hd)
  have inv1 : 1 ≤ eps⁻¹ := (one_le_inv₀ heps).mpr hepsOne
  have hf : 1 ≤ ⌊eps⁻¹⌋₊ := (Nat.one_le_floor_iff _).mpr inv1
  have hk : 1 < K := by dsimp [K]; omega
  have hKR : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hKe : eps⁻¹ < (K:ℝ) := by simpa [K] using Nat.lt_floor_add_one eps⁻¹
  have hKupper : (K:ℝ) ≤ 2/eps := by
    dsimp [K]; push_cast
    have h := Nat.floor_le (inv_nonneg.mpr heps.le)
    linarith [show 2/eps = 2*eps⁻¹ by ring]
  have hsub : (D:ℝ)-S ≤ eps/2*D := by linarith [Nat.le_ceil ((1-eps/2)*(D:ℝ))]
  have hp : K*(D-S) ≤ D := by
    have hh : (K:ℝ)*((D:ℝ)-S) ≤ D := calc
      _ ≤ (2/eps)*(eps/2*D) := mul_le_mul hKupper hsub (sub_nonneg.mpr (by exact_mod_cast hs)) (by positivity)
      _ = _ := by field_simp
    exact_mod_cast (show (K:ℝ)*((D-S:ℕ):ℝ) ≤ D by rw [Nat.cast_sub hs]; exact hh)
  obtain ⟨P,hPS,hPK,hout⟩ := VisibleCompression.restricted_code hs' hs hk hp
  refine ⟨P,hPS,?_,?_⟩
  · rw [hPK]
    have hfC : ⌊eps⁻¹⌋₊ ≤ ⌈eps⁻¹⌉₊ := by
      exact_mod_cast (Nat.floor_le (inv_nonneg.mpr heps.le)).trans (Nat.le_ceil eps⁻¹)
    have hpow : K ≤ 2^⌈eps⁻¹⌉₊ := by dsimp [K]; have : ⌈eps⁻¹⌉₊ < 2^⌈eps⁻¹⌉₊ := Nat.lt_two_pow_self; omega
    have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hKR (show (K:ℝ) ≤ 2^⌈eps⁻¹⌉₊ by exact_mod_cast hpow)
    simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] using hh
  · intro x
    have hke : (K:ℝ)⁻¹ ≤ eps := by rw [inv_le_comm₀ hKR heps]; exact hKe.le
    exact le_trans (by nlinarith [mul_nonneg heps.le (sub_nonneg.mpr hepsOne)] : (1-eps)^2 ≤ 1-(K:ℝ)⁻¹) (hout x)
end
