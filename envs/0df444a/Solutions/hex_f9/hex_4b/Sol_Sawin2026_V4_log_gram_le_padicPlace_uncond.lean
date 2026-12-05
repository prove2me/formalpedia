-- Prove2me | solution 1 for Sawin2026.V4.log_gram_le_padicPlace_uncond
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T16:45:04.184194+00:00
-- url     : https://prove2.me/submissions/53679563-1028-40f1-aa28-d432279958b9

import Definitions.hex_70.hex_af.Def_GRHLeanT016
import Definitions.hex_ed.hex_db.Def_Sawin2026_Defs

-- GRHLean (Def_GRHLeanT000) makes Classical.decEq a global instance; undo it here.
attribute [-instance] Classical.decEq Classical.propDecidable

/-!
Proof library for Sawin's reformulation of Theorem C over ℚ (V1: global index; V2: prime-by-prime
index in the shape of `GRHLean.Data.IndexLe`). Not Theorem C itself.
-/

namespace Sawin2026.Lib

open Sawin2026 Matrix

lemma det_map_int {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (M.map (Int.cast : ℤ → ℚ)).det = (M.det : ℚ) :=
  (RingHom.map_det (Int.castRingHom ℚ) M).symm

lemma det_map_rat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    (M.map (Rat.cast : ℚ → ℝ)).det = (M.det : ℝ) :=
  (RingHom.map_det (Rat.castHom ℝ) M).symm

lemma map_mul_rat {n m d : ℕ} (A : Matrix (Fin n) (Fin m) ℚ) (M : Matrix (Fin m) (Fin d) ℚ) :
    (A * M).map (Rat.cast : ℚ → ℝ) = A.map (Rat.cast : ℚ → ℝ) * M.map (Rat.cast : ℚ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply]

lemma gram_mul {n d : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (M : Matrix (Fin n) (Fin d) ℚ) :
    gram (A * M) = ((A.det : ℚ) : ℝ) ^ 2 * gram M := by
  unfold gram
  rw [map_mul_rat, Matrix.transpose_mul,
    show A.map (Rat.cast : ℚ → ℝ) * M.map (Rat.cast : ℚ → ℝ) *
        ((M.map (Rat.cast : ℚ → ℝ))ᵀ * (A.map (Rat.cast : ℚ → ℝ))ᵀ)
      = A.map (Rat.cast : ℚ → ℝ) * (M.map (Rat.cast : ℚ → ℝ) * (M.map (Rat.cast : ℚ → ℝ))ᵀ) *
        (A.map (Rat.cast : ℚ → ℝ))ᵀ by
      simp only [Matrix.mul_assoc],
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_map_rat]
  ring

lemma gram_nonneg {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℚ) : 0 ≤ gram M := by
  unfold gram
  have h := Matrix.posSemidef_self_mul_conjTranspose (M.map (Rat.cast : ℚ → ℝ))
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h.det_nonneg

/-- Core inequality: if `u` (integer, `det u ≠ 0`) makes every row of `u · y` integral, where
`y = A · B` with `det A ≠ 0` and `B` a saturated basis, then `G(B) ≤ det(u)² · G(y)`. -/
theorem gram_le_index_mul_gram {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) (hB : IsSaturatedBasis B)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0)
    (u : Matrix (Fin n) (Fin n) ℤ) (hu : u.det ≠ 0)
    (huy : ∀ i, IsIntVec ((u.map (Int.cast : ℤ → ℚ) * (A * B.map (Int.cast : ℤ → ℚ))) i)) :
    gram (B.map (Int.cast : ℤ → ℚ)) ≤ ((u.det : ℚ) : ℝ) ^ 2 * gram (A * B.map (Int.cast : ℤ → ℚ)) := by
  set C := u.map (Int.cast : ℤ → ℚ) * A with hC
  -- each row of `C` is integral, by saturation
  have hrow : ∀ i, IsIntVec (C i) := by
    intro i
    apply hB.2
    have := huy i
    rwa [← Matrix.mul_assoc, ← hC, show (C * B.map (Int.cast : ℤ → ℚ)) i
      = C i ᵥ* B.map (Int.cast : ℤ → ℚ) from rfl] at this
  choose Z hZ using hrow
  have hCZ : C = (Matrix.of fun i j => Z i j).map (Int.cast : ℤ → ℚ) := by
    ext i j; simp [hZ i j]
  have hdetC : C.det = ((Matrix.of fun i j => Z i j).det : ℚ) := by
    rw [hCZ, det_map_int]
  have hCne : C.det ≠ 0 := by
    rw [hC, Matrix.det_mul, det_map_int]
    exact mul_ne_zero (by exact_mod_cast hu) hA
  set z := (Matrix.of fun i j => Z i j).det
  have hz : z ≠ 0 := by intro h; apply hCne; rw [hdetC, h]; simp
  have hz1 : (1 : ℝ) ≤ ((z : ℚ) : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ z ^ 2 := by nlinarith [sq_nonneg z, Int.one_le_abs hz, sq_abs z]
    exact_mod_cast this
  have key : ((u.det : ℚ) : ℝ) ^ 2 * ((A.det : ℚ) : ℝ) ^ 2 = ((z : ℚ) : ℝ) ^ 2 := by
    rw [← mul_pow, ← Rat.cast_mul, ← hdetC, hC, Matrix.det_mul, det_map_int]
  rw [gram_mul, ← mul_assoc, key]
  have := gram_nonneg (B.map (Int.cast : ℤ → ℚ))
  nlinarith

/-! ### Existence of a saturated basis -/

lemma clear_den {k : ℕ} (v : Fin k → ℚ) : ∃ N : ℤ, N ≠ 0 ∧ ∀ j, ∃ z : ℤ, (N : ℚ) * v j = z := by
  refine ⟨∏ j, ((v j).den : ℤ), ?_, fun j => ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr (fun j _ => by exact_mod_cast (v j).den_nz)
  · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j => ((v j).den : ℤ)) (Finset.mem_univ j)
    refine ⟨c * (v j).num, ?_⟩
    rw [hc]; push_cast
    rw [← Rat.mul_den_eq_num]; ring

lemma indep_cast {m d : ℕ} (r : Fin m → Fin d → ℤ) (h : LinearIndependent ℤ r) :
    LinearIndependent ℚ (fun k j => (r k j : ℚ)) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg k
  obtain ⟨N, hN, hz⟩ := clear_den g
  choose z hz using hz
  have hsum : ∑ i, z i • r i = 0 := by
    funext j
    have hj := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
    have : ((∑ i, z i * r i j : ℤ) : ℚ) = 0 := by
      push_cast
      simp_rw [← hz]
      rw [show ∑ i, (N : ℚ) * g i * (r i j : ℚ) = (N : ℚ) * ∑ i, g i * (r i j : ℚ) by
        rw [Finset.mul_sum]; ring_nf, hj, mul_zero]
    exact_mod_cast this
  have hzk := h z hsum k
  have := hz k
  rw [hzk, Int.cast_zero] at this
  exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hN)

/-- The integer points of a rational subspace. -/
def castL (d : ℕ) : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℚ) where
  toFun z j := z j
  map_add' a b := by ext; simp
  map_smul' c a := by ext; simp

lemma castL_injective (d : ℕ) : Function.Injective (castL d) := by
  intro a b h; funext j; have := congrFun h j; simpa [castL] using this

/-- Every `ℚ`-independent family `y` is `A · B` with `B` a saturated basis of `ℤ^d ∩ span_ℚ y`
and `det A ≠ 0`. -/
theorem exists_saturatedBasis {n d : ℕ} (y : Matrix (Fin n) (Fin d) ℚ)
    (hy : LinearIndependent ℚ (fun i => y i)) :
    ∃ (B : Matrix (Fin n) (Fin d) ℤ) (A : Matrix (Fin n) (Fin n) ℚ),
      IsSaturatedBasis B ∧ A.det ≠ 0 ∧ y = A * B.map (Int.cast : ℤ → ℚ) := by
  classical
  set W : Submodule ℚ (Fin d → ℚ) := Submodule.span ℚ (Set.range fun i => y i) with hW
  set Λ : Submodule ℤ (Fin d → ℤ) := (W.restrictScalars ℤ).comap (castL d) with hΛ
  obtain ⟨m, bΛ⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin d)) Λ
  set r : Fin m → Fin d → ℤ := fun k => (bΛ k : Fin d → ℤ) with hr
  have hr_ind : LinearIndependent ℤ r :=
    bΛ.linearIndependent.map' Λ.subtype (Submodule.ker_subtype Λ)
  set rq : Fin m → Fin d → ℚ := fun k j => (r k j : ℚ) with hrq
  have hrq_ind : LinearIndependent ℚ rq := indep_cast r hr_ind
  have hrq_mem : ∀ k, rq k ∈ W := fun k => (bΛ k).2
  -- integer vectors in `W` are integer combinations of `r`
  have hint : ∀ z : Fin d → ℤ, castL d z ∈ W → ∃ e : Fin m → ℤ, ∑ k, e k • r k = z := by
    intro z hz
    refine ⟨fun k => bΛ.repr ⟨z, hz⟩ k, ?_⟩
    have h1 := congrArg Subtype.val (bΛ.sum_repr ⟨z, hz⟩)
    rw [Submodule.coe_sum] at h1
    simp only [Submodule.coe_smul] at h1
    exact h1
  -- each `y i` lies in the span of `rq`
  have hy_span : ∀ i, y i ∈ Submodule.span ℚ (Set.range rq) := by
    intro i
    obtain ⟨N, hN, hz⟩ := clear_den (y i)
    choose z hz using hz
    have hzW : castL d z ∈ W := by
      have : castL d z = (N : ℚ) • y i := by
        funext j; simp [castL, hz j]
      rw [this]; exact W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨e, he⟩ := hint z hzW
    have hyi : y i = (N : ℚ)⁻¹ • ∑ k, (e k : ℚ) • rq k := by
      have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN
      funext j
      have := congrFun he j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      have h2 : ∑ k, (e k : ℚ) * rq k j = (N : ℚ) * y i j := by
        rw [hz j, ← this]; push_cast; rfl
      rw [h2]; field_simp
    rw [hyi]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  -- dimensions agree
  have hspan : Submodule.span ℚ (Set.range rq) = W := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hrq_mem k)
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hy_span i)
  have hmn : m = n := by
    have h1 := finrank_span_eq_card hrq_ind
    have h2 := finrank_span_eq_card hy
    rw [hspan, hW] at h1
    simpa using h1.symm.trans h2
  subst hmn
  set B : Matrix (Fin m) (Fin d) ℤ := Matrix.of fun k j => r k j with hB
  have hBq : ∀ k, B.map (Int.cast : ℤ → ℚ) k = rq k := fun k => rfl
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hy_span i)
  set A : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i k => c i k with hA
  have hyA : y = A * B.map (Int.cast : ℤ → ℚ) := by
    ext i j
    rw [← hc i]
    simp [Matrix.mul_apply, Finset.sum_apply, A, B, rq]
  refine ⟨B, A, ⟨?_, ?_⟩, ?_, hyA⟩
  · exact hrq_ind
  · intro cc hcc
    choose zz hzz using hcc
    have hzW : castL d zz ∈ W := by
      have : castL d zz = ∑ k, cc k • rq k := by
        funext j; simp only [castL, LinearMap.coe_mk, AddHom.coe_mk, ← hzz j]
        simp [Matrix.vecMul, dotProduct, B, rq]
      rw [this]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hrq_mem k)
    obtain ⟨e, he⟩ := hint zz hzW
    have heq : ∑ k, (cc k - e k) • rq k = 0 := by
      funext j
      have h1 := congrFun he j
      have h2 := hzz j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        Pi.zero_apply] at h1 ⊢
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply] at h2
      have h3 : ∑ k, (e k : ℚ) * rq k j = (zz j : ℚ) := by
        rw [← h1]; push_cast; rfl
      rw [h3, ← h2]
      simp [B, rq]
    have := (Fintype.linearIndependent_iff.mp hrq_ind) _ heq
    intro k
    exact ⟨e k, sub_eq_zero.mp (this k)⟩
  · intro hdet
    obtain ⟨v, hv, hvA⟩ := (Matrix.exists_vecMul_eq_zero_iff).mpr hdet
    have hvy : ∑ i, v i • y i = 0 := by
      have : v ᵥ* y = 0 := by rw [hyA, ← Matrix.vecMul_vecMul, hvA, Matrix.zero_vecMul]
      funext j
      have := congrFun this j
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using this
    exact hv (funext fun i => (Fintype.linearIndependent_iff.mp hy) v hvy i)

/-! ### Log form and the equivalence -/

lemma gram_eq_cast {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℚ) :
    gram M = (((M * Mᵀ).det : ℚ) : ℝ) := by
  rw [gram, ← det_map_rat, map_mul_rat, Matrix.transpose_map]

lemma gram_pos {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℚ) (hM : LinearIndependent ℚ (fun i => M i)) :
    0 < gram M := by
  refine lt_of_le_of_ne (gram_nonneg M) (Ne.symm ?_)
  rw [gram_eq_cast, Rat.cast_ne_zero]
  intro h
  obtain ⟨v, hv, hvM⟩ := (Matrix.exists_vecMul_eq_zero_iff).mpr h
  have hw : (v ᵥ* M) ⬝ᵥ (v ᵥ* M) = 0 := by
    have : (v ᵥ* (M * Mᵀ)) ⬝ᵥ v = 0 := by rw [hvM, zero_dotProduct]
    rwa [← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_transpose] at this
  have hw0 : v ᵥ* M = 0 := dotProduct_self_eq_zero.mp hw
  have hsum : ∑ i, v i • M i = 0 := by
    funext j
    have := congrFun hw0 j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using this
  exact hv (funext fun i => (Fintype.linearIndependent_iff.mp hM) v hsum i)

/-- Log form of the core inequality: `log G(B) ≤ log G(y) + 2 log |det u|`. -/
theorem log_gram_le {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) (hB : IsSaturatedBasis B)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0)
    (u : Matrix (Fin n) (Fin n) ℤ) (hu : u.det ≠ 0)
    (huy : ∀ i, IsIntVec ((u.map (Int.cast : ℤ → ℚ) * (A * B.map (Int.cast : ℤ → ℚ))) i)) :
    Real.log (gram (B.map (Int.cast : ℤ → ℚ))) ≤
      Real.log (gram (A * B.map (Int.cast : ℤ → ℚ))) + 2 * Real.log |(u.det : ℝ)| := by
  have hGB := gram_pos _ hB.1
  have hA' : ((A.det : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hA
  have hGy : 0 < gram (A * B.map (Int.cast : ℤ → ℚ)) := by
    rw [gram_mul]; exact mul_pos (sq_pos_of_ne_zero hA') hGB
  have hu' : ((u.det : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hu
  have hle := gram_le_index_mul_gram B hB A hA u hu huy
  calc Real.log (gram (B.map (Int.cast : ℤ → ℚ)))
      ≤ Real.log (((u.det : ℚ) : ℝ) ^ 2 * gram (A * B.map (Int.cast : ℤ → ℚ))) :=
        Real.log_le_log hGB hle
    _ = Real.log (gram (A * B.map (Int.cast : ℤ → ℚ))) + 2 * Real.log |(u.det : ℝ)| := by
        rw [Real.log_mul (pow_ne_zero 2 hu') hGy.ne', Real.log_pow, Real.log_abs, Rat.cast_intCast]
        norm_num; ring

/-- Sawin's reformulation over `ℚ`. For every threshold `X` and rank bound `r`, the bound of
Theorem C's shape, `X ≤ log G(y) + 2 log |det u|` for every independent family `y` of rank at
least `r` and every admissible `u`, holds if and only if every saturated sublattice of `ℤ^d` of
rank at least `r` (given by a saturated basis `B`) has `X ≤ log G(B)`. -/
theorem C_shape_iff_sublattice_floor (d r : ℕ) (X : ℝ) :
    (∀ n, r ≤ n → ∀ (y : Matrix (Fin n) (Fin d) ℚ), LinearIndependent ℚ (fun i => y i) →
        ∀ u, Admissible y u → X ≤ Real.log (gram y) + 2 * Real.log |(u.det : ℝ)|) ↔
    (∀ n, r ≤ n → ∀ (B : Matrix (Fin n) (Fin d) ℤ), IsSaturatedBasis B →
        X ≤ Real.log (gram (B.map (Int.cast : ℤ → ℚ)))) := by
  constructor
  · intro h n hn B hB
    have h1 := h n hn (B.map (Int.cast : ℤ → ℚ)) hB.1 1 ⟨by simp, fun i j => ?_⟩
    · simpa using h1
    · refine ⟨B i j, ?_⟩
      simp
  · intro h n hn y hy u hu
    obtain ⟨B, A, hB, hA, rfl⟩ := exists_saturatedBasis y hy
    exact (h n hn B hB).trans (log_gram_le B hB A hA u hu.1 hu.2)

/-! ## V2: the prime-by-prime index (shape of `GRHLean.Data.IndexLe`), still over `ℚ` -/

/-- The `l`-integral rationals form a subring of `ℚ`. -/
def locSubring (l : ℕ) (hl : l.Prime) : Subring ℚ where
  carrier := {q | IsLocInt l q}
  mul_mem' {a b} ha hb h :=
    (hl.prime.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb
  one_mem' h := hl.ne_one (Nat.dvd_one.mp (by simpa using h))
  add_mem' {a b} ha hb h :=
    (hl.prime.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb
  zero_mem' h := hl.ne_one (Nat.dvd_one.mp (by simpa using h))
  neg_mem' {a} ha := by simpa [IsLocInt, Rat.neg_den] using ha

lemma det_locInt {n l : ℕ} (hl : l.Prime) (u : Matrix (Fin n) (Fin n) ℚ)
    (hu : ∀ i k, IsLocInt l (u i k)) : IsLocInt l u.det := by
  set S := locSubring l hl
  let u' : Matrix (Fin n) (Fin n) S := fun i k => ⟨u i k, hu i k⟩
  have hu' : S.subtype.mapMatrix u' = u := by ext i k; rfl
  have h := RingHom.map_det S.subtype u'
  rw [hu'] at h
  rw [← h]
  exact (u'.det).2

/-- Global saturation gives local saturation at every prime. -/
lemma loc_saturated {n d l : ℕ} (hl : l.Prime) (B : Matrix (Fin n) (Fin d) ℤ)
    (hB : IsSaturatedBasis B) (c : Fin n → ℚ)
    (hc : ∀ j, IsLocInt l ((c ᵥ* B.map (Int.cast : ℤ → ℚ)) j)) : ∀ i, IsLocInt l (c i) := by
  set w := c ᵥ* B.map (Int.cast : ℤ → ℚ) with hw
  set m : ℕ := ∏ j, (w j).den with hm
  have hlm : ¬ l ∣ m := by
    rw [hm, Prime.dvd_finsetProd_iff hl.prime]
    rintro ⟨j, -, hj⟩
    exact hc j hj
  have hm0 : (m : ℚ) ≠ 0 := by
    rw [hm]; push_cast
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => by exact_mod_cast (w j).den_nz)
  have hint : IsIntVec ((fun i => (m : ℚ) * c i) ᵥ* B.map (Int.cast : ℤ → ℚ)) := by
    intro j
    have hvm : (fun i => (m : ℚ) * c i) ᵥ* B.map (Int.cast : ℤ → ℚ) = (m : ℚ) • w := by
      rw [hw, ← Matrix.smul_vecMul]; rfl
    rw [hvm]
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j => (w j).den) (Finset.mem_univ j)
    refine ⟨k * (w j).num, ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hm, hk]; push_cast
    rw [← Rat.mul_den_eq_num]; ring
  intro i
  obtain ⟨z, hz⟩ := hB.2 _ hint i
  have hci : c i = Rat.divInt z m := by
    rw [Rat.divInt_eq_div]; push_cast
    field_simp; linarith [hz]
  have hd : ((c i).den : ℤ) ∣ (m : ℤ) := by rw [hci]; exact Rat.den_dvd z m
  intro hlc
  exact hlm (hlc.trans (Int.natCast_dvd_natCast.mp hd))

lemma padicValRat_nonneg_of_locInt {l : ℕ} (q : ℚ) (hq : IsLocInt l q) : 0 ≤ padicValRat l q := by
  show 0 ≤ (padicValInt l q.num : ℤ) - padicValNat l q.den
  rw [padicValNat.eq_zero_of_not_dvd hq]; simp

lemma padicValRat_of_dvd_den {l : ℕ} (hl : l.Prime) (q : ℚ) (h : l ∣ q.den) :
    padicValRat l q = -(padicValNat l q.den : ℤ) := by
  show (padicValInt l q.num : ℤ) - padicValNat l q.den = _
  have hnum : ¬ (l : ℤ) ∣ q.num := by
    intro hn
    have h1 : l ∣ q.num.natAbs := Int.natCast_dvd.mp hn
    have h2 : l ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h1 h
    rw [Nat.Coprime.gcd_eq_one q.reduced] at h2
    exact hl.ne_one (Nat.dvd_one.mp h2)
  rw [padicValInt.eq_zero_of_not_dvd hnum]; simp

/-- One prime: a local certificate at `l` pays for the `l`-part of the denominator of `det A`. -/
lemma local_cost {n d l : ℕ} (hl : l.Prime) (B : Matrix (Fin n) (Fin d) ℤ) (hB : IsSaturatedBasis B)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0) (e : ℝ) (u : Matrix (Fin n) (Fin n) ℚ)
    (hue : Real.exp (-e) ≤ (padicNorm l u.det : ℝ))
    (huy : ∀ i j, IsLocInt l ((u * (A * B.map (Int.cast : ℤ → ℚ))) i j))
    (hdvd : l ∣ A.det.den) : (padicValNat l A.det.den : ℝ) * Real.log l ≤ e := by
  have : Fact l.Prime := ⟨hl⟩
  have hu0 : u.det ≠ 0 := by
    intro h
    rw [h, padicNorm.zero, Rat.cast_zero] at hue
    exact absurd hue (not_le.mpr (Real.exp_pos _))
  have hrows : ∀ i k, IsLocInt l ((u * A) i k) := by
    intro i
    apply loc_saturated hl B hB
    intro j
    have := huy i j
    rwa [← Matrix.mul_assoc] at this
  have hC := padicValRat_nonneg_of_locInt _ (det_locInt hl _ hrows)
  rw [Matrix.det_mul, padicValRat.mul hu0 hA, padicValRat_of_dvd_den hl _ hdvd] at hC
  have hv : (padicValNat l A.det.den : ℝ) ≤ (padicValRat l u.det : ℝ) := by
    have h : ((padicValNat l A.det.den : ℤ) : ℝ) ≤ ((padicValRat l u.det : ℤ) : ℝ) :=
      Int.cast_le.mpr (by omega)
    simpa using h
  rw [padicNorm.eq_zpow_of_nonzero hu0, Rat.cast_zpow, Rat.cast_natCast] at hue
  have hlog := Real.log_le_log (Real.exp_pos _) hue
  rw [Real.log_exp, Real.log_zpow] at hlog
  have hlpos : 0 < Real.log l := Real.log_pos (by exact_mod_cast hl.one_lt)
  push_cast at hlog
  nlinarith [mul_le_mul_of_nonneg_right hv hlpos.le]

/-- V2 core inequality, prime by prime. `e l` is the cost at the prime `l`, every finite sum of
costs is at most `δ` (the shape of `GRHLean.Data.IndexLe`), and at each prime `l` there is a
rational matrix `u` (it need not be `l`-integral, unlike in `IndexLe`) with `exp (-e l) ≤ ‖det u‖_l` making every row of `u · y` `l`-integral.
Then `log G(B) ≤ log G(y) + 2δ`. -/
theorem log_gram_le_local {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) (hB : IsSaturatedBasis B)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0) (e : ℕ → ℝ) (δ : ℝ)
    (he : ∀ U : Finset ℕ, ∑ l ∈ U, e l ≤ δ)
    (hloc : ∀ l, l.Prime → ∃ u : Matrix (Fin n) (Fin n) ℚ,
      Real.exp (-e l) ≤ (padicNorm l u.det : ℝ) ∧
      ∀ i j, IsLocInt l ((u * (A * B.map (Int.cast : ℤ → ℚ))) i j)) :
    Real.log (gram (B.map (Int.cast : ℤ → ℚ))) ≤
      Real.log (gram (A * B.map (Int.cast : ℤ → ℚ))) + 2 * δ := by
  have hden : Real.log (A.det.den : ℝ) ≤ δ := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) (he _)
    rw [Nat.support_factorization] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨u, hue, huy⟩ := hloc p hpp
    rw [Nat.factorization_def _ hpp]
    exact local_cost hpp B hB A hA (e p) u hue huy (Nat.dvd_of_mem_primeFactors hp)
  have hnum : (A.det : ℝ) * A.det.den = A.det.num := by exact_mod_cast Rat.mul_den_eq_num A.det
  have hA' : (A.det : ℝ) ≠ 0 := by exact_mod_cast hA
  have hden0 : (A.det.den : ℝ) ≠ 0 := by exact_mod_cast A.det.den_nz
  have hlogA : -δ ≤ Real.log |(A.det : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(A.det.num : ℝ)| := by
      have : A.det.num ≠ 0 := Rat.num_ne_zero.mpr hA
      exact_mod_cast Int.one_le_abs this
    have h2 : Real.log |(A.det : ℝ)| + Real.log (A.det.den : ℝ) = Real.log |(A.det.num : ℝ)| := by
      rw [← Real.log_mul (abs_ne_zero.mpr hA') hden0, ← hnum, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < A.det.den)]
    linarith [Real.log_nonneg h1]
  have hGB := gram_pos _ hB.1
  have hy : Real.log (gram (A * B.map (Int.cast : ℤ → ℚ))) =
      2 * Real.log |(A.det : ℝ)| + Real.log (gram (B.map (Int.cast : ℤ → ℚ))) := by
    rw [gram_mul, Real.log_mul (pow_ne_zero 2 hA') hGB.ne', Real.log_pow, Real.log_abs]
    simp only [Nat.cast_ofNat]
  linarith

/-- V2 equivalence: the prime-by-prime form of Theorem C's shape holds iff the V1 sublattice floor
holds. -/
theorem C_shape_local_iff_sublattice_floor (d r : ℕ) (X : ℝ) :
    (∀ n, r ≤ n → ∀ (y : Matrix (Fin n) (Fin d) ℚ), LinearIndependent ℚ (fun i => y i) →
        ∀ e δ, LocalCert y e δ → X ≤ Real.log (gram y) + 2 * δ) ↔
    (∀ n, r ≤ n → ∀ (B : Matrix (Fin n) (Fin d) ℤ), IsSaturatedBasis B →
        X ≤ Real.log (gram (B.map (Int.cast : ℤ → ℚ)))) := by
  constructor
  · intro h n hn B hB
    have h1 := h n hn (B.map (Int.cast : ℤ → ℚ)) hB.1 (fun _ => 0) 0
      ⟨fun U => by simp, fun l hl => ⟨1, by simp, fun i j => ?_⟩⟩
    · simpa using h1
    · simp [IsLocInt, hl.ne_one]
  · rintro h n hn y hy e δ ⟨he, hloc⟩
    obtain ⟨B, A, hB, hA, rfl⟩ := exists_saturatedBasis y hy
    exact (h n hn B hB).trans (log_gram_le_local B hB A hA e δ he hloc)

/-- Bridge: a global certificate is a local one with `δ = log |det u|`, so V2 contains V1. -/
theorem localCert_of_admissible {n d : ℕ} (y : Matrix (Fin n) (Fin d) ℚ)
    (u : Matrix (Fin n) (Fin n) ℤ) (hu : Admissible y u) :
    LocalCert y (globalCost u) (Real.log |(u.det : ℝ)|) := by
  set N := u.det.natAbs with hN
  refine ⟨fun U => ?_, fun l hl => ⟨u.map (Int.cast : ℤ → ℚ), ?_, fun i j => ?_⟩⟩
  · have hlogN : Real.log |(u.det : ℝ)| = Real.log (N : ℝ) := by
      rw [hN, Nat.cast_natAbs, Int.cast_abs]
    rw [hlogN, Real.log_nat_eq_sum_factorization, Finsupp.sum]
    have hnn : ∀ l, 0 ≤ globalCost u l := fun l =>
      mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg l)
    calc ∑ l ∈ U, globalCost u l
        ≤ ∑ l ∈ U ∪ N.factorization.support, globalCost u l :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun i _ _ => hnn i)
      _ = ∑ l ∈ N.factorization.support, globalCost u l := by
          refine (Finset.sum_subset Finset.subset_union_right fun x _ hx => ?_).symm
          rw [globalCost, ← hN, Finsupp.notMem_support_iff.mp hx]; simp
      _ = _ := rfl
  · have : Fact l.Prime := ⟨hl⟩
    have hdet : ((u.det : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hu.1
    rw [det_map_int, padicNorm.eq_zpow_of_nonzero hdet, padicValRat.of_int, Rat.cast_zpow,
      Rat.cast_natCast]
    have hv : (padicValInt l u.det : ℕ) = N.factorization l := by
      rw [Nat.factorization_def _ hl]; rfl
    rw [hv, globalCost, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log (by exact_mod_cast hl.pos), _root_.zpow_neg, zpow_natCast]
  · obtain ⟨z, hz⟩ := hu.2 i j
    rw [hz]
    simp [IsLocInt, hl.ne_one]

end Sawin2026.Lib


/-!
# Sawin's reformulation of Theorem C, V4a: certificates at an ultrametric place

V2 used rational certificates and `padicNorm`. `GRHLean.Data.IndexLe` uses complex certificates
measured through a place `ℂ → ℂ_[ℓ]`. Goal of this file (ANALYSIS until the gate passes): the V2 inequality for certificates with
complex entries measured through any ring hom `φ : ℂ →+* K` into an ultrametric normed field that
restricts to the `ℓ`-adic norm on the rationals.

Draft (2026-12-06). Not published.
-/

open Matrix

namespace Sawin2026.V4

open Sawin2026 Sawin2026.Lib

/-- Saturation, read modulo a prime: the rows of `B mod ℓ` are linearly independent. -/
lemma rows_indep_mod {n d l : ℕ} [Fact l.Prime] (B : Matrix (Fin n) (Fin d) ℤ)
    (hB : IsSaturatedBasis B) :
    LinearIndependent (ZMod l) (B.map (Int.cast : ℤ → ZMod l)).row := by
  have hl : l.Prime := Fact.out
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  -- lift `g` to naturals below `l`, divide by `l`
  set c : Fin n → ℚ := fun k => ((g k).val : ℚ) / l with hc
  have hint : IsIntVec (c ᵥ* B.map (Int.cast : ℤ → ℚ)) := by
    intro j
    have hj := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, row, map_apply, smul_eq_mul,
      Pi.zero_apply] at hj
    have hdvd : (l : ℤ) ∣ ∑ k, ((g k).val : ℤ) * B k j := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simpa using hj
    obtain ⟨z, hz⟩ := hdvd
    refine ⟨z, ?_⟩
    have hl0 : (l : ℚ) ≠ 0 := by exact_mod_cast hl.ne_zero
    have hz' : ((∑ k, ((g k).val : ℤ) * B k j : ℤ) : ℚ) = (l : ℚ) * z := by
      rw [hz]; push_cast; ring
    simp only [vecMul, dotProduct, hc, map_apply]
    push_cast at hz'
    field_simp
    rw [← Finset.sum_div, hz']
    field_simp
  obtain ⟨z, hz⟩ := hB.2 c hint i
  have hl0 : (l : ℚ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hv : ((g i).val : ℚ) = l * z := by
    have := hz; simp only [hc] at this; field_simp at this; linarith
  have hlt : (g i).val < l := ZMod.val_lt (g i)
  have hz0 : z = 0 := by
    have h1 : ((g i).val : ℤ) = l * z := by exact_mod_cast hv
    have h2 : (0 : ℤ) ≤ (g i).val := Int.natCast_nonneg _
    have h3 : ((g i).val : ℤ) < l := by exact_mod_cast hlt
    have hlpos : (0 : ℤ) < l := by exact_mod_cast hl.pos
    nlinarith
  have : (g i).val = 0 := by
    have h1 : ((g i).val : ℚ) = 0 := by rw [hv, hz0]; simp
    exact_mod_cast h1
  exact (ZMod.val_eq_zero (g i)).mp this

/-- Saturation gives, for each prime `ℓ`, an integer matrix `C` with `ℓ ∤ det (B C)`
(a right inverse of `B` modulo `ℓ`). -/
lemma exists_rightInv_mod {n d l : ℕ} [Fact l.Prime] (B : Matrix (Fin n) (Fin d) ℤ)
    (hB : IsSaturatedBasis B) :
    ∃ C : Matrix (Fin d) (Fin n) ℤ, ¬ (l : ℤ) ∣ (B * C).det := by
  set Bl := B.map (Int.cast : ℤ → ZMod l) with hBl
  have hrank : Bl.rank = n := by
    rw [(rows_indep_mod B hB).rank_matrix, Fintype.card_fin]
  have htop : LinearMap.range Bl.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, hrank, Module.finrank_fin_fun]
  obtain ⟨g, hg⟩ := Bl.mulVecLin.exists_rightInverse_of_surjective htop
  set Cl := LinearMap.toMatrix' g with hCl
  have hBC : Bl * Cl = 1 := by
    have h := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, ← Matrix.toLin'_apply',
      LinearMap.toMatrix'_toLin'] at h
  set C := Cl.map (fun x => ((x.val : ℕ) : ℤ)) with hC
  refine ⟨C, ?_⟩
  have h1 : (Int.castRingHom (ZMod l)).mapMatrix (B * C) = 1 := by
    show (B * C).map (Int.castRingHom (ZMod l)) = 1
    rw [Matrix.map_mul, ← hBC, hBl]
    congr 1
    ext i j
    simp [hC]
  have h2 : (((B * C).det : ℤ) : ZMod l) = 1 := by
    have := RingHom.map_det (Int.castRingHom (ZMod l)) (B * C)
    rw [h1, Matrix.det_one] at this
    simpa using this
  intro hdvd
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd] at h2
  exact zero_ne_one h2

section Place

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- The closed unit ball of an ultrametric normed field is a subring. -/
def ballSubring (K : Type*) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    show ‖a * b‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

/-- A matrix product with entries in the unit ball has determinant in the unit ball. -/
lemma norm_det_mul_le_one {n d : ℕ} (P : Matrix (Fin n) (Fin d) K) (Q : Matrix (Fin d) (Fin n) K)
    (hP : ∀ i j, ‖P i j‖ ≤ 1) (hQ : ∀ i j, ‖Q i j‖ ≤ 1) : ‖(P * Q).det‖ ≤ 1 := by
  set S := ballSubring K
  let P' : Matrix (Fin n) (Fin d) S := fun i j => ⟨P i j, hP i j⟩
  let Q' : Matrix (Fin d) (Fin n) S := fun i j => ⟨Q i j, hQ i j⟩
  have hPQ : S.subtype.mapMatrix (P' * Q') = P * Q := by
    show (P' * Q').map S.subtype = P * Q
    rw [Matrix.map_mul]; rfl
  rw [← hPQ, ← RingHom.map_det]
  exact (P' * Q').det.2

/-- The core inequality at an ultrametric place: if `u · y` is integral at the place, with
`y = A B` and `B` saturated, then `‖φ (det u)‖ · |det A|_ℓ ≤ 1`. -/
lemma place_bound {n d l : ℕ} [Fact l.Prime] (φ : ℂ →+* K)
    (hφ : ∀ q : ℚ, ‖φ (q : ℂ)‖ = (padicNorm l q : ℝ))
    (B : Matrix (Fin n) (Fin d) ℤ) (hB : IsSaturatedBasis B) (A : Matrix (Fin n) (Fin n) ℚ)
    (u : Matrix (Fin n) (Fin n) ℂ)
    (hu : ∀ i j, ‖φ ((u * (A * B.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℂ)) i j)‖ ≤ 1) :
    ‖φ u.det‖ * (padicNorm l A.det : ℝ) ≤ 1 := by
  obtain ⟨C, hC⟩ := exists_rightInv_mod (l := l) B hB
  set yC := (A * B.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℂ) with hyC
  set CC := C.map (Int.cast : ℤ → ℂ) with hCC
  have hball := norm_det_mul_le_one ((u * yC).map φ) (CC.map φ)
    (fun i j => hu i j) (fun i j => by simp [hCC, IsUltrametricDist.norm_intCast_le_one])
  rw [← Matrix.map_mul, show (u * yC * CC).map φ = φ.mapMatrix (u * yC * CC) from rfl,
    ← RingHom.map_det] at hball
  have hy : yC * CC = A.map (Rat.cast : ℚ → ℂ) * (B * C).map (Int.cast : ℤ → ℂ) := by
    have h1 : yC = A.map (Rat.castHom ℂ) * (B.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℂ) := by
      rw [hyC, ← Matrix.map_mul]; rfl
    have h2 : (B.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℂ) = B.map (Int.castRingHom ℂ) := by
      ext i j; simp
    rw [h1, h2, Matrix.mul_assoc, hCC]
    congr 1
    rw [show C.map (Int.cast : ℤ → ℂ) = C.map (Int.castRingHom ℂ) from rfl, ← Matrix.map_mul]
    rfl
  have hdA : (A.map (Rat.cast : ℚ → ℂ)).det = (A.det : ℂ) :=
    (RingHom.map_det (Rat.castHom ℂ) A).symm
  have hdBC : ((B * C).map (Int.cast : ℤ → ℂ)).det = (((B * C).det : ℚ) : ℂ) := by
    rw [Rat.cast_intCast]; exact (RingHom.map_det (Int.castRingHom ℂ) (B * C)).symm
  rw [Matrix.mul_assoc, Matrix.det_mul, hy, Matrix.det_mul, hdA, hdBC, map_mul, map_mul,
    norm_mul, norm_mul, hφ, hφ] at hball
  have h1 : (padicNorm l (((B * C).det : ℤ) : ℚ) : ℝ) = 1 := by
    rw [(padicNorm.int_eq_one_iff _).mpr hC]; simp
  rwa [h1, mul_one] at hball

/-- One prime: a certificate at an ultrametric place gives a rational certificate (`A⁻¹`) of
at most the same cost, in the shape V2 uses. -/
lemma ratCert_of_place {n d l : ℕ} [Fact l.Prime] (φ : ℂ →+* K)
    (hφ : ∀ q : ℚ, ‖φ (q : ℂ)‖ = (padicNorm l q : ℝ))
    (B : Matrix (Fin n) (Fin d) ℤ) (hB : IsSaturatedBasis B)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0) (c : ℝ) (u : Matrix (Fin n) (Fin n) ℂ)
    (hue : Real.exp (-c) ≤ ‖φ u.det‖)
    (huy : ∀ i j, ‖φ ((u * (A * B.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℂ)) i j)‖ ≤ 1) :
    ∃ u' : Matrix (Fin n) (Fin n) ℚ, Real.exp (-c) ≤ (padicNorm l u'.det : ℝ) ∧
      ∀ i j, IsLocInt l ((u' * (A * B.map (Int.cast : ℤ → ℚ))) i j) := by
  have hl : l.Prime := Fact.out
  have hb := place_bound φ hφ B hB A u huy
  have hpA : (0 : ℝ) < (padicNorm l A.det : ℝ) := by
    have h0 : padicNorm l A.det ≠ 0 := padicNorm.nonzero hA
    have h1 : 0 ≤ padicNorm l A.det := padicNorm.nonneg _
    exact_mod_cast lt_of_le_of_ne h1 (Ne.symm h0)
  have hinv : (padicNorm l A⁻¹.det : ℝ) = (padicNorm l A.det : ℝ)⁻¹ := by
    have hm := padicNorm.mul (p := l) A.det A.det⁻¹
    rw [mul_inv_cancel₀ hA, padicNorm.one] at hm
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have hm' : (1 : ℝ) = (padicNorm l A.det : ℝ) * (padicNorm l A.det⁻¹ : ℝ) := by
      exact_mod_cast hm
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hm'.symm)
  refine ⟨A⁻¹, ?_, fun i j => ?_⟩
  · rw [hinv]
    refine hue.trans ?_
    rw [← one_div, le_div_iff₀ hpA]
    exact hb
  · have hc : A⁻¹ * (A * B.map (Int.cast : ℤ → ℚ)) = B.map (Int.cast : ℤ → ℚ) :=
      Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hA)
    simp only [hc, IsLocInt, map_apply, Rat.den_intCast, Nat.dvd_one]
    exact hl.ne_one

end Place

/-- **V4a.** The V2 covolume inequality with certificates of complex entries, measured at an
ultrametric place `φ ℓ : ℂ →+* K ℓ` that restricts to the `ℓ`-adic norm on `ℚ`. -/
theorem log_gram_le_place {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) (hB : IsSaturatedBasis B)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0) (e : ℕ → ℝ) (δ : ℝ)
    (he : ∀ U : Finset ℕ, ∑ l ∈ U, e l ≤ δ)
    (K : ℕ → Type*) [∀ l, NormedField (K l)] [∀ l, IsUltrametricDist (K l)]
    (φ : ∀ l, ℂ →+* K l) (hφ : ∀ l, l.Prime → ∀ q : ℚ, ‖φ l (q : ℂ)‖ = (padicNorm l q : ℝ))
    (hloc : ∀ l, l.Prime → ∃ u : Matrix (Fin n) (Fin n) ℂ,
      Real.exp (-e l) ≤ ‖φ l u.det‖ ∧
      ∀ i j, ‖φ l ((u * (A * B.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℂ)) i j)‖ ≤ 1) :
    Real.log (gram (B.map (Int.cast : ℤ → ℚ))) ≤
      Real.log (gram (A * B.map (Int.cast : ℤ → ℚ))) + 2 * δ := by
  refine log_gram_le_local B hB A hA e δ he (fun l hl => ?_)
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨u, hue, huy⟩ := hloc l hl
  exact ratCert_of_place (φ l) (hφ l hl) B hB A hA (e l) u hue huy


end Sawin2026.V4

/-! ## V4a at the places of `GRHLean`

`GRHLean.PadicPlace l` is a choice of ring hom `ιₚ : ℂ →+* ℂ_[l]` (Def_GRHLeanT016, line 512).
-/

namespace Sawin2026.V4

open Sawin2026 Sawin2026.Lib

lemma norm_ratCast_padicComplex (l : ℕ) [Fact l.Prime] (q : ℚ) :
    ‖(q : ℂ_[l])‖ = (padicNorm l q : ℝ) := by
  have h : (q : ℂ_[l]) = (((q : ℚ_[l]) : PadicAlgCl l) : ℂ_[l]) := by
    rw [PadicComplex.coe_eq, map_ratCast, map_ratCast]
  rw [h, PadicComplex.norm_extends, PadicAlgCl.norm_extends, Padic.eq_padicNorm]

/-- A `GRHLean` place restricts to the `l`-adic norm on the rationals. -/
lemma norm_padicPlace_ratCast {l : ℕ} [Fact l.Prime] (ι : GRHLean.PadicPlace l) (q : ℚ) :
    ‖ι.ιₚ (q : ℂ)‖ = (padicNorm l q : ℝ) := by
  rw [map_ratCast]; exact norm_ratCast_padicComplex l q

/-- **V4a at the `GRHLean` places.** Certificates with complex entries, measured by
`‖ιₚ (det u)‖` for a `GRHLean.PadicPlace`, give the V2 covolume inequality. The hypothesis
`hplace` (each prime has a place) is the classical existence of a field embedding `ℂ → ℂ_[l]`;
it is assumed here, not proved. -/
theorem log_gram_le_padicPlace {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) (hB : IsSaturatedBasis B)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0) (e : ℕ → ℝ) (δ : ℝ)
    (he : ∀ U : Finset ℕ, ∑ l ∈ U, e l ≤ δ)
    (hplace : ∀ l (_ : Fact l.Prime), Nonempty (GRHLean.PadicPlace l))
    (hloc : ∀ l [Fact l.Prime] (ι : GRHLean.PadicPlace l), ∃ u : Matrix (Fin n) (Fin n) ℂ,
      Real.exp (-e l) ≤ ‖ι.ιₚ u.det‖ ∧
      ∀ i j, ‖ι.ιₚ ((u * (A * B.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℂ)) i j)‖ ≤ 1) :
    Real.log (gram (B.map (Int.cast : ℤ → ℚ))) ≤
      Real.log (gram (A * B.map (Int.cast : ℤ → ℚ))) + 2 * δ := by
  refine log_gram_le_local B hB A hA e δ he (fun l hl => ?_)
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨ι⟩ := hplace l this
  obtain ⟨u, hue, huy⟩ := hloc l ι
  exact ratCert_of_place ι.ιₚ (norm_padicPlace_ratCast ι) B hB A hA (e l) u hue huy

end Sawin2026.V4



/-! ## Every prime has a `p`-adic place: a ring hom `ℂ →+* ℂ_[p]`

`ℂ` and `ℂ_[p]` are algebraically closed of characteristic zero and both have cardinality
`𝔠`, so they are isomorphic as abstract fields (Steinitz). Mathlib has the isomorphism theorem
(`IsAlgClosed.ringEquiv_of_equiv_of_charZero`) and the lower bound `𝔠 ≤ #ℂ_[p]`; the upper
bound `#ℂ_[p] ≤ 𝔠` is proved here from the chain of dense maps `ℚ → ℚ_[p]`,
`PadicAlgCl p → ℂ_[p]` and the algebraic bound `#PadicAlgCl p ≤ max #ℚ_[p] ℵ₀`. -/

namespace Sawin2026.Hplace

open Cardinal

/-- A Fréchet-Urysohn Hausdorff space with a dense map from `Y` has at most `#(ℕ → Y)`
points: each point is the limit of a sequence in the range, and limits are unique. -/
theorem mk_le_of_denseRange {X Y : Type} [TopologicalSpace X] [FrechetUrysohnSpace X]
    [T2Space X] (f : Y → X) (hf : DenseRange f) : #X ≤ #(ℕ → Y) := by
  have hseq : ∀ x : X, ∃ u : ℕ → Y, Filter.Tendsto (f ∘ u) Filter.atTop (nhds x) := by
    intro x
    obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 (hf.closure_eq ▸ Set.mem_univ x)
    choose u hu using hs
    refine ⟨u, ?_⟩
    have : f ∘ u = s := funext hu
    rw [this]
    exact hlim
  choose g hg using hseq
  refine mk_le_of_injective (f := g) ?_
  intro x y hxy
  have h1 := hg x
  rw [hxy] at h1
  exact tendsto_nhds_unique h1 (hg y)

theorem mk_nat_arrow_le_continuum {Y : Type} (hY : #Y ≤ 𝔠) : #(ℕ → Y) ≤ 𝔠 := by
  rw [← power_def, mk_nat]
  calc #Y ^ ℵ₀ ≤ 𝔠 ^ ℵ₀ := power_le_power_right hY
    _ = 𝔠 := continuum_power_aleph0

theorem mk_padic_le (p : ℕ) [Fact p.Prime] : #ℚ_[p] ≤ 𝔠 :=
  (mk_le_of_denseRange _ (Padic.denseRange_ratCast p)).trans
    (mk_nat_arrow_le_continuum ((mk_eq_aleph0 ℚ).le.trans aleph0_lt_continuum.le))

theorem mk_padicAlgCl_le (p : ℕ) [Fact p.Prime] : #(PadicAlgCl p) ≤ 𝔠 :=
  (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans
    (max_le (mk_padic_le p) aleph0_lt_continuum.le)

theorem mk_padicComplex (p : ℕ) [Fact p.Prime] : #ℂ_[p] = 𝔠 :=
  le_antisymm
    ((mk_le_of_denseRange _ UniformSpace.Completion.denseRange_coe).trans
      (mk_nat_arrow_le_continuum (mk_padicAlgCl_le p)))
    (continuum_le_cardinal_of_nontriviallyNormedField ℂ_[p])

/-- `ℂ ≃+* ℂ_[p]` as abstract fields (uses choice; not continuous). -/
theorem nonempty_ringEquiv (p : ℕ) [Fact p.Prime] : Nonempty (ℂ ≃+* ℂ_[p]) := by
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (by rw [mk_complex]; exact aleph0_lt_continuum)
    ?_
  exact Cardinal.eq.1 (by rw [mk_complex, mk_padicComplex])

/-- Every prime carries a GRHLean `PadicPlace`, discharging the `hplace` hypothesis. -/
theorem nonempty_padicPlace (p : ℕ) [Fact p.Prime] : Nonempty (GRHLean.PadicPlace p) :=
  (nonempty_ringEquiv p).map fun e => ⟨e.toRingHom⟩

end Sawin2026.Hplace

namespace Sawin2026.V4

open Sawin2026 Matrix

/-- `log_gram_le_padicPlace` with the place-existence hypothesis discharged: every prime has a
GRHLean `PadicPlace` (`Sawin2026.Hplace.nonempty_padicPlace`). -/
theorem log_gram_le_padicPlace_uncond {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) (hB : IsSaturatedBasis B)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0) (e : ℕ → ℝ) (δ : ℝ)
    (he : ∀ U : Finset ℕ, ∑ l ∈ U, e l ≤ δ)
    (hloc : ∀ l [Fact l.Prime] (ι : GRHLean.PadicPlace l), ∃ u : Matrix (Fin n) (Fin n) ℂ,
      Real.exp (-e l) ≤ ‖ι.ιₚ u.det‖ ∧
      ∀ i j, ‖ι.ιₚ ((u * (A * B.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℂ)) i j)‖ ≤ 1) :
    Real.log (gram (B.map (Int.cast : ℤ → ℚ))) ≤
      Real.log (gram (A * B.map (Int.cast : ℤ → ℚ))) + 2 * δ :=
  log_gram_le_padicPlace B hB A hA e δ he (fun l _ => Sawin2026.Hplace.nonempty_padicPlace l) hloc

end Sawin2026.V4


open Sawin2026.V4 Sawin2026 in
theorem solution {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) (hB : IsSaturatedBasis B)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0) (e : ℕ → ℝ) (δ : ℝ)
    (he : ∀ U : Finset ℕ, ∑ l ∈ U, e l ≤ δ)
    (hloc : ∀ l [Fact l.Prime] (ι : GRHLean.PadicPlace l), ∃ u : Matrix (Fin n) (Fin n) ℂ,
      Real.exp (-e l) ≤ ‖ι.ιₚ u.det‖ ∧
      ∀ i j, ‖ι.ιₚ ((u * (A * B.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℂ)) i j)‖ ≤ 1) :
    Real.log (gram (B.map (Int.cast : ℤ → ℚ))) ≤
      Real.log (gram (A * B.map (Int.cast : ℤ → ℚ))) + 2 * δ :=
  Sawin2026.V4.log_gram_le_padicPlace_uncond B hB A hA e δ he hloc
