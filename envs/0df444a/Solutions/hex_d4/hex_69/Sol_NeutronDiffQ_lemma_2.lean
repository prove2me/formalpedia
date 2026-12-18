-- Prove2me | solution 1 for NeutronDiffQ.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:57:16.089778+00:00
-- url     : https://prove2.me/submissions/aa4dfef4-5bce-49ad-9ae8-41bf83999720

import Mathlib
import Definitions.hex_6b.hex_42.Def_NeutronDiffQ_FEM

open MeasureTheory
open scoped Matrix
open NeutronDiffQ HunterPDE.Shared

namespace L2Aux


lemma multiIndexList_single {d : ℕ} (i : Fin d) :
    multiIndexList (Pi.single i 1 : Fin d → ℕ) = [i] := by
  unfold multiIndexList
  have h1 : ∀ j : Fin d, List.replicate ((Pi.single i 1 : Fin d → ℕ) j) j =
      if j = i then [j] else [] := by
    intro j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  simp only [h1]
  have key : ∀ L : List (Fin d), L.flatMap (fun j => if j = i then [j] else []) =
      List.replicate (L.count i) i := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.flatMap_cons, ih, List.count_cons]
      by_cases h : a = i
      · subst h; simp [List.replicate_succ]
      · simp [h]
  rw [key, List.count_eq_one_of_mem (List.nodup_finRange d) (List.mem_finRange i)]
  rfl

lemma multiDeriv_single {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) :
    multiDeriv φ (Pi.single i 1) = fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  unfold multiDeriv
  rw [multiIndexList_single]
  rfl

/-- A Lipschitz function has the a.e. line derivative as weak derivative. -/
lemma hasWeakDeriv_lip {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {C : NNReal} (hf : LipschitzWith C f) (i : Fin d) :
    HasWeakDeriv Ω (Pi.single i 1) f (fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1)) := by
  refine ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn _,
    (hf.locallyIntegrable_lineDeriv _).locallyIntegrableOn _, fun φ hφ => ?_⟩
  obtain ⟨hφs, hφc, hφΩ⟩ := hφ
  obtain ⟨Cφ, hCφ⟩ := hφs.lipschitzWith_of_hasCompactSupport hφc (by simp)
  have hdiff : Differentiable ℝ φ := hφs.differentiable (by simp)
  have h1 : ∫ x in Ω, lineDeriv ℝ f x (EuclideanSpace.single i 1) * φ x =
      ∫ x, lineDeriv ℝ f x (EuclideanSpace.single i 1) * φ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφΩ h)), mul_zero]
  have h2 : ∫ x in Ω, f x * multiDeriv φ (Pi.single i 1) x =
      ∫ x, f x * multiDeriv φ (Pi.single i 1) x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [multiDeriv_single]
    have hx' : x ∉ tsupport φ := fun h => hx (hφΩ h)
    have : fderiv ℝ φ x = 0 := by
      have := (tsupport_fderiv_subset ℝ (f := φ)).mt hx'
      exact image_eq_zero_of_notMem_tsupport this
    simp [this]
  rw [h1, h2, hf.integral_lineDeriv_mul_eq hCφ hφc, multiDeriv_single]
  have h3 : ∀ x, lineDeriv ℝ φ x (-EuclideanSpace.single i 1) * f x =
      -(f x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
    intro x
    rw [(hdiff x).lineDeriv_eq_fderiv, map_neg]; ring
  simp only [h3, integral_neg, Finset.sum_pi_single', Finset.mem_univ, if_true, pow_one]
  ring

/-- Weak derivatives are unique a.e. on an open set. -/
lemma weakDeriv_ae_eq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (α : Fin d → ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : HasWeakDeriv Ω α f g) :
    weakDeriv Ω α f =ᵐ[volume.restrict Ω] g := by
  have hex : ∃ g, HasWeakDeriv Ω α f g := ⟨g, hg⟩
  have hg' : HasWeakDeriv Ω α f (weakDeriv Ω α f) := by
    unfold weakDeriv; rw [dif_pos hex]; exact hex.choose_spec
  set g' := weakDeriv Ω α f
  have hint : ∀ (k : EuclideanSpace ℝ (Fin d) → ℝ), LocallyIntegrableOn k Ω volume →
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsTestFunction Ω φ →
      Integrable (fun x => k x * φ x) (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
        ∫ x in Ω, k x * φ x = ∫ x, k x * φ x := by
    intro k hk φ hφ
    obtain ⟨hφs, hφc, hφΩ⟩ := hφ
    have hK : IsCompact (tsupport φ) := hφc
    have hkK : IntegrableOn k (tsupport φ) := hk.integrableOn_compact_subset hφΩ hK
    have hprod : IntegrableOn (fun x => k x * φ x) (tsupport φ) :=
      hkK.mul_continuousOn hφs.continuous.continuousOn hK
    have hzero : ∀ x ∉ tsupport φ, k x * φ x = 0 := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    refine ⟨hprod.integrable_of_forall_notMem_eq_zero hzero, ?_⟩
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    exact hzero x (fun h => hx (hφΩ h))
  have h0 : ∀ᵐ x ∂volume, x ∈ Ω → (g' - g) x = 0 := by
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg'.2.1.sub hg.2.1)
    intro φ hφs hφc hφΩ
    have hφ : IsTestFunction Ω φ := ⟨hφs, hφc, hφΩ⟩
    have e1 := hg'.2.2 φ hφ
    have e2 := hg.2.2 φ hφ
    obtain ⟨i1, j1⟩ := hint g' hg'.2.1 φ hφ
    obtain ⟨i2, j2⟩ := hint g hg.2.1 φ hφ
    have : ∫ x, φ x • (g' - g) x = (∫ x, g' x * φ x) - ∫ x, g x * φ x := by
      calc ∫ x, φ x • (g' - g) x = ∫ x, (g' x * φ x - g x * φ x) := by
            congr 1; ext x; simp only [smul_eq_mul, Pi.sub_apply]; ring
        _ = (∫ x, g' x * φ x) - ∫ x, g x * φ x := integral_sub i1 i2
    rw [this, ← j1, ← j2, e1, e2, sub_self]
  rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
  filter_upwards [h0] with x hx hxΩ
  have := hx hxΩ
  simpa [sub_eq_zero] using this



/-- The 1D stiffness matrix `n · tridiag(-1, 2, -1)` on the `n-1` interior nodes. -/
noncomputable def T (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  fun a b => (n : ℝ) * (if a = b then 2 else if (a : ℕ) = (b : ℕ) + 1 ∨ (b : ℕ) = (a : ℕ) + 1
    then -1 else 0)

/-- Summation by parts for the second difference. -/
lemma sbp (V : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (V (k + 1) - V k) ^ 2 =
      ∑ a ∈ Finset.range N, V (a + 1) * (2 * V (a + 1) - V a - V (a + 2)) +
        (V 0 ^ 2 - V 0 * V 1 + V (N + 1) ^ 2 - V N * V (N + 1)) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- `(T v)_a = n (2 V(a+1) − V(a) − V(a+2))` for `v_a = V(a+1)`, `V 0 = V n = 0`. -/
lemma T_mulVec (n : ℕ) (V : ℕ → ℝ) (h0 : V 0 = 0) (hn : V n = 0) (a : Fin (n - 1)) :
    (T n *ᵥ fun b : Fin (n - 1) => V ((b : ℕ) + 1)) a =
      (n : ℝ) * (2 * V ((a : ℕ) + 1) - V a - V ((a : ℕ) + 2)) := by
  have ha := a.isLt
  simp only [Matrix.mulVec, dotProduct, T]
  have e : ∀ b : Fin (n - 1), (n : ℝ) * (if a = b then 2 else
      if (a : ℕ) = (b : ℕ) + 1 ∨ (b : ℕ) = (a : ℕ) + 1 then -1 else 0) * V ((b : ℕ) + 1) =
      (n : ℝ) * (2 * (if (b : ℕ) = a then V ((b : ℕ) + 1) else 0) -
        (if (b : ℕ) + 1 = a then V ((b : ℕ) + 1) else 0) -
        (if (b : ℕ) = (a : ℕ) + 1 then V ((b : ℕ) + 1) else 0)) := by
    intro b
    by_cases h1 : a = b
    · subst h1; simp; ring
    · have h1' : (b : ℕ) ≠ a := fun h => h1 (Fin.ext h.symm)
      by_cases h2 : (a : ℕ) = (b : ℕ) + 1
      · have h3 : ¬ ((b : ℕ) = (a : ℕ) + 1) := by omega
        simp only [eq_false h1, eq_false h1', eq_true h2.symm, eq_false h3, eq_true h2,
          true_or, if_true, if_false]
        ring
      · by_cases h3 : (b : ℕ) = (a : ℕ) + 1
        · have h2' : ¬ ((b : ℕ) + 1 = a) := fun h => h2 h.symm
          simp only [eq_false h1, eq_false h1', eq_false h2, eq_false h2', eq_true h3,
            or_true, if_true, if_false]
          ring
        · have h2' : ¬ ((b : ℕ) + 1 = a) := fun h => h2 h.symm
          simp only [eq_false h1, eq_false h1', eq_false h2, eq_false h2', eq_false h3,
            or_false, if_false]
          ring
  simp only [e]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun b => if b = (a : ℕ) then V (b + 1) else 0),
    Fin.sum_univ_eq_sum_range (fun b => if b + 1 = (a : ℕ) then V (b + 1) else 0),
    Fin.sum_univ_eq_sum_range (fun b => if b = (a : ℕ) + 1 then V (b + 1) else 0)]
  rw [Finset.sum_ite_eq' (Finset.range (n - 1)) (a : ℕ), if_pos (Finset.mem_range.mpr ha)]
  have hA : ∑ b ∈ Finset.range (n - 1), (if b + 1 = (a : ℕ) then V (b + 1) else 0) = V a := by
    rcases Nat.eq_zero_or_pos (a : ℕ) with h | h
    · rw [h, h0]
      exact Finset.sum_eq_zero fun b _ => by simp
    · rw [Finset.sum_eq_single ((a : ℕ) - 1)]
      · rw [if_pos (by omega)]; congr 1; omega
      · intro b _ hb; rw [if_neg (by omega)]
      · intro hb; exact absurd (Finset.mem_range.mpr (by omega)) hb
  have hB : ∑ b ∈ Finset.range (n - 1), (if b = (a : ℕ) + 1 then V (b + 1) else 0) =
      V ((a : ℕ) + 2) := by
    rw [Finset.sum_ite_eq' (Finset.range (n - 1)) ((a : ℕ) + 1)]
    split_ifs with h
    · rfl
    · have : (a : ℕ) + 2 = n := by simp at h; omega
      rw [this, hn]
  rw [hA, hB]


/-- Extension of `v` by the ghost values `V 0 = V n = 0`. -/
noncomputable def ext (n : ℕ) (v : Fin (n - 1) → ℝ) (k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k < n then v ⟨k - 1, by omega⟩ else 0

lemma ext_zero (n : ℕ) (v : Fin (n - 1) → ℝ) : ext n v 0 = 0 := by simp [ext]

lemma ext_n (n : ℕ) (v : Fin (n - 1) → ℝ) : ext n v n = 0 := by simp [ext]

lemma ext_succ (n : ℕ) (v : Fin (n - 1) → ℝ) (a : Fin (n - 1)) : ext n v ((a : ℕ) + 1) = v a := by
  have := a.isLt
  simp only [ext]
  rw [dif_pos (by omega)]
  congr 1

lemma sum_v_sq (n : ℕ) (v : Fin (n - 1) → ℝ) :
    ∑ a, v a ^ 2 = ∑ a ∈ Finset.range (n - 1), ext n v (a + 1) ^ 2 := by
  calc ∑ a, v a ^ 2 = ∑ a : Fin (n - 1), ext n v ((a : ℕ) + 1) ^ 2 := by simp only [ext_succ]
    _ = ∑ a ∈ Finset.range (n - 1), ext n v (a + 1) ^ 2 :=
        Fin.sum_univ_eq_sum_range (fun a => ext n v (a + 1) ^ 2) (n - 1)

lemma quad_T (n : ℕ) (hn : 2 ≤ n) (v : Fin (n - 1) → ℝ) :
    ∑ a, v a * ∑ b, T n a b * v b =
      (n : ℝ) * ∑ k ∈ Finset.range n, (ext n v (k + 1) - ext n v k) ^ 2 := by
  have hv : v = fun b : Fin (n - 1) => ext n v ((b : ℕ) + 1) :=
    funext fun b => (ext_succ n v b).symm
  have key : ∀ a : Fin (n - 1), ∑ b, T n a b * v b =
      (n : ℝ) * (2 * ext n v ((a : ℕ) + 1) - ext n v a - ext n v ((a : ℕ) + 2)) := by
    intro a
    have := T_mulVec n (ext n v) (ext_zero n v) (ext_n n v) a
    rw [← hv] at this
    exact this
  simp only [key]
  have hva : ∀ a : Fin (n - 1), v a = ext n v ((a : ℕ) + 1) := fun a => (ext_succ n v a).symm
  simp only [hva]
  rw [Fin.sum_univ_eq_sum_range (fun a => ext n v (a + 1) * ((n : ℝ) *
    (2 * ext n v (a + 1) - ext n v a - ext n v (a + 2))))]
  have hs := sbp (ext n v) (n - 1)
  rw [show n - 1 + 1 = n by omega, ext_zero, ext_n] at hs
  rw [hs, mul_add, Finset.mul_sum]
  have hb : (0 : ℝ) ^ 2 - 0 * ext n v 1 + 0 ^ 2 - ext n v (n - 1) * 0 = 0 := by ring
  rw [hb, mul_zero, add_zero]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma quad_lower (n : ℕ) (hn : 2 ≤ n) (v : Fin (n - 1) → ℝ) :
    1 / (n : ℝ) * ∑ a, v a ^ 2 ≤ ∑ a, v a * ∑ b, T n a b * v b := by
  rw [quad_T n hn, sum_v_sq]
  set V := ext n v
  set E := ∑ k ∈ Finset.range n, (V (k + 1) - V k) ^ 2 with hE
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hpt : ∀ j ∈ Finset.range (n - 1), V (j + 1) ^ 2 ≤ n * E := by
    intro j hj
    have hj' : j + 1 ≤ n := by simp at hj; omega
    have htel : V (j + 1) = ∑ k ∈ Finset.range (j + 1), (V (k + 1) - V k) := by
      rw [Finset.sum_range_sub, show V 0 = 0 from ext_zero n v, sub_zero]
    rw [htel]
    calc (∑ k ∈ Finset.range (j + 1), (V (k + 1) - V k)) ^ 2
        ≤ ((Finset.range (j + 1)).card : ℝ) * ∑ k ∈ Finset.range (j + 1), (V (k + 1) - V k) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (n : ℝ) * E := by
          rw [Finset.card_range]
          apply mul_le_mul (by exact_mod_cast hj') _ (Finset.sum_nonneg fun k _ => sq_nonneg _)
            hnpos.le
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hj')
            fun k _ _ => sq_nonneg _
  have hsum : ∑ j ∈ Finset.range (n - 1), V (j + 1) ^ 2 ≤ (n : ℝ) * (n * E) := by
    calc ∑ j ∈ Finset.range (n - 1), V (j + 1) ^ 2 ≤ ∑ j ∈ Finset.range (n - 1), (n : ℝ) * E :=
          Finset.sum_le_sum hpt
      _ = ((n - 1 : ℕ) : ℝ) * (n * E) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (n * E) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.sub_le n 1
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hnpos]
  nlinarith

lemma quad_upper (n : ℕ) (hn : 2 ≤ n) (v : Fin (n - 1) → ℝ) :
    ∑ a, v a * ∑ b, T n a b * v b ≤ 4 * (n : ℝ) * ∑ a, v a ^ 2 := by
  rw [quad_T n hn, sum_v_sq]
  set V := ext n v
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : ∑ k ∈ Finset.range n, V (k + 1) ^ 2 = ∑ j ∈ Finset.range (n - 1), V (j + 1) ^ 2 := by
    conv_lhs => rw [show n = n - 1 + 1 by omega]
    rw [Finset.sum_range_succ, show n - 1 + 1 = n by omega, show V n = 0 from ext_n n v]
    simp
  have h2 : ∑ k ∈ Finset.range n, V k ^ 2 = ∑ j ∈ Finset.range (n - 1), V (j + 1) ^ 2 := by
    conv_lhs => rw [show n = n - 1 + 1 by omega]
    rw [Finset.sum_range_succ', show V 0 = 0 from ext_zero n v]
    simp
  have h3 : ∑ k ∈ Finset.range n, (V (k + 1) - V k) ^ 2 ≤
      ∑ k ∈ Finset.range n, (2 * V (k + 1) ^ 2 + 2 * V k ^ 2) :=
    Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (V (k + 1) + V k)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2] at h3
  nlinarith

lemma T_symm (n : ℕ) : (T n).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, T]
  by_cases h : b = a
  · subst h; rfl
  · have h' : a ≠ b := fun e => h e.symm
    simp only [h, h', if_false]
    congr 2
    exact propext or_comm

lemma T_eig (n : ℕ) (θ : ℝ) (hθ : Real.sin (n * θ) = 0) :
    T n *ᵥ (fun b : Fin (n - 1) => Real.sin (((b : ℕ) + 1 : ℕ) * θ)) =
      ((n : ℝ) * (2 - 2 * Real.cos θ)) • (fun b : Fin (n - 1) => Real.sin (((b : ℕ) + 1 : ℕ) * θ)) := by
  funext a
  have h := T_mulVec n (fun k => Real.sin (k * θ)) (by simp) (by simpa using hθ) a
  rw [h, Pi.smul_apply, smul_eq_mul]
  have e1 : Real.sin (((a : ℕ) : ℝ) * θ) = Real.sin ((((a : ℕ) + 1 : ℕ) : ℝ) * θ - θ) := by
    congr 1; push_cast; ring
  have e2 : Real.sin ((((a : ℕ) + 2 : ℕ) : ℝ) * θ) =
      Real.sin ((((a : ℕ) + 1 : ℕ) : ℝ) * θ + θ) := by
    congr 1; push_cast; ring
  rw [e1, e2, Real.sin_sub, Real.sin_add]
  ring

lemma mem_spectrum_of_eig {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (v : ι → ℝ)
    (hv : v ≠ 0) (l : ℝ) (h : M *ᵥ v = l • v) : l ∈ spectrum ℝ M := by
  rw [spectrum.mem_iff]
  intro hunit
  have hdet : (algebraMap ℝ (Matrix ι ι ℝ) l - M).det ≠ 0 := by
    rw [Matrix.isUnit_iff_isUnit_det] at hunit
    exact hunit.ne_zero
  apply hv
  apply Matrix.eq_zero_of_mulVec_eq_zero hdet
  rw [Matrix.sub_mulVec, h, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_self]



lemma hat_lip (n m : ℕ) : LipschitzWith (n : NNReal) (hat n m) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [hat, Real.dist_eq, NNReal.coe_natCast]
  calc |max 0 (1 - |(n : ℝ) * x - m|) - max 0 (1 - |(n : ℝ) * y - m|)|
      ≤ |(1 - |(n : ℝ) * x - m|) - (1 - |(n : ℝ) * y - m|)| := by
        rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
    _ = abs (|(n : ℝ) * y - m| - |(n : ℝ) * x - m|) := by congr 1; ring
    _ ≤ |((n : ℝ) * y - m) - ((n : ℝ) * x - m)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = n * |x - y| := by
        rw [show ((n : ℝ) * y - m) - ((n : ℝ) * x - m) = -((n : ℝ) * (x - y)) by ring, abs_neg,
          abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]

lemma nodal1_eq (n : ℕ) (m : Node 1 n) (x : EuclideanSpace ℝ (Fin 1)) :
    nodal 1 n m x = hat n ((m 0 : ℕ) + 1) (x 0) := by
  simp [nodal]

lemma nodal1_lip (n : ℕ) (m : Node 1 n) : LipschitzWith (n : NNReal) (nodal 1 n m) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [nodal1_eq, nodal1_eq]
  calc dist (hat n ((m 0 : ℕ) + 1) (x 0)) (hat n ((m 0 : ℕ) + 1) (y 0))
      ≤ n * dist (x 0) (y 0) := (hat_lip n _).dist_le_mul _ _
    _ ≤ n * dist x y := by
        apply mul_le_mul_of_nonneg_left (PiLp.dist_apply_le x y 0) (by positivity)

lemma lineDeriv1 (n : ℕ) (m : Node 1 n) (x : EuclideanSpace ℝ (Fin 1)) :
    lineDeriv ℝ (nodal 1 n m) x (EuclideanSpace.single 0 1) = deriv (hat n ((m 0 : ℕ) + 1)) (x 0) := by
  unfold lineDeriv
  have : (fun t : ℝ => nodal 1 n m (x + t • EuclideanSpace.single 0 1)) =
      fun t => hat n ((m 0 : ℕ) + 1) (x 0 + t) := by
    funext t; rw [nodal1_eq]; simp
  rw [this, deriv_comp_const_add, add_zero]

lemma isOpen_cube (d : ℕ) : IsOpen (openUnitCube d) := by
  have : openUnitCube d = ⋂ i, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹' Set.Ioo 0 1 := by
    ext x; simp [openUnitCube]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)


/-- The hat function `φ_{a+1}` on the cell `[k/n, (k+1)/n]`. -/
noncomputable def loc (n p a : ℕ) (t : ℝ) : ℝ :=
  if a = p then (n : ℝ) * t - p else if a + 1 = p then (p : ℝ) + 1 - (n : ℝ) * t else 0

lemma hat_on_cell (n p a : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (ht : t ∈ Set.Icc ((p : ℝ) / n) (((p : ℝ) + 1) / n)) : hat n (a + 1) t = loc n p a t := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := ht
  rw [div_le_iff₀ hnpos] at h1
  rw [le_div_iff₀ hnpos] at h2
  have h1' : (p : ℝ) ≤ n * t := by linarith
  have h2' : (n : ℝ) * t ≤ p + 1 := by linarith
  unfold hat loc
  push_cast
  split_ifs with ha hb
  · subst ha
    rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
  · have : (a : ℝ) + 1 = p := by exact_mod_cast hb
    rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; linarith
  · apply max_eq_left
    rcases Nat.lt_or_ge a p with h | h
    · have : a + 1 < p := by omega
      have : (a : ℝ) + 1 + 1 ≤ p := by exact_mod_cast this
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : p < a := by omega
      have : (p : ℝ) + 1 ≤ a := by exact_mod_cast this
      rw [abs_of_nonpos (by linarith)]; linarith

/-- The slope of `φ_{a+1}` on the cell `k`. -/
noncomputable def slope (n a k : ℕ) : ℝ :=
  (n : ℝ) * ((if a = k then 1 else 0) - (if a + 1 = k then 1 else 0))

lemma deriv_hat_on_cell (n k a : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (ht : t ∈ Set.Ioo ((k : ℝ) / n) (((k : ℝ) + 1) / n)) :
    deriv (hat n (a + 1)) t = slope n a k := by
  have hev : hat n (a + 1) =ᶠ[nhds t] loc n k a := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact hat_on_cell n k a hn s hs
  rw [hev.deriv_eq]
  unfold loc slope
  by_cases h1 : a = k
  · subst h1
    simp only [if_true]
    have : a + 1 ≠ a := by omega
    simp only [this, if_false]
    rw [deriv_sub_const, deriv_const_mul _ differentiableAt_id, deriv_id'']; ring
  · by_cases h2 : a + 1 = k
    · simp only [h1, h2, if_false, if_true]
      rw [deriv_const_sub, deriv_const_mul _ differentiableAt_id, deriv_id'']; ring
    · simp only [h1, h2, if_false]
      simp

lemma hat_deriv_bound (n m : ℕ) (t : ℝ) : ‖deriv (hat n m) t‖ ≤ n := by
  have := norm_deriv_le_of_lipschitz (x₀ := t) (hat_lip n m)
  simpa using this

lemma int_cell (n k a b : ℕ) (hn : 1 ≤ n) :
    ∫ t in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), deriv (hat n (a + 1)) t * deriv (hat n (b + 1)) t =
      1 / n * (slope n a k * slope n b k) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : (k : ℝ) / n ≤ ((k : ℝ) + 1) / n := div_le_div_of_nonneg_right (by linarith) hnpos.le
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (g := fun _ => slope n a k * slope n b k)
      (fun t ht => by simp only; rw [deriv_hat_on_cell n k a hn t ht,
        deriv_hat_on_cell n k b hn t ht]),
    setIntegral_const, Real.volume_real_Ioo_of_le hle, smul_eq_mul]
  congr 1
  field_simp
  ring

lemma int01 (n : ℕ) (hn : 2 ≤ n) (a b : ℕ) (ha : a + 2 ≤ n) (hb : b + 2 ≤ n) :
    ∫ t in Set.Ioo (0 : ℝ) 1, deriv (hat n (a + 1)) t * deriv (hat n (b + 1)) t =
      (n : ℝ) * (2 * (if a = b then 1 else 0) - (if b + 1 = a then 1 else 0) -
        (if b = a + 1 then 1 else 0)) := by
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun t => deriv (hat n (a + 1)) t * deriv (hat n (b + 1)) t)
    (a := fun k : ℕ => (k : ℝ) / n) (n := n) (fun k _ => by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le
        (div_le_div_of_nonneg_right (by push_cast; linarith) hnpos.le)).mpr ?_
      refine Measure.integrableOn_of_bounded (M := (n : ℝ) * n) ?_ ?_ ?_
      · rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
      · exact ((measurable_deriv _).mul (measurable_deriv _)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun t => ?_
        rw [norm_mul]
        exact mul_le_mul (hat_deriv_bound n _ t) (hat_deriv_bound n _ t) (norm_nonneg _)
          (by positivity))
  simp only [Nat.cast_zero, zero_div, Nat.cast_add, Nat.cast_one] at hsum
  rw [div_self hnpos.ne'] at hsum
  rw [← hsum]
  simp only [int_cell n _ a b hn1, slope]
  -- the sum of slope products
  have hδ : ∀ (c : ℕ) (g : ℕ → ℝ), c < n →
      ∑ k ∈ Finset.range n, (if c = k then (1 : ℝ) else 0) * g k = g c := by
    intro c g hc
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hc)]
  have e : ∀ k, 1 / (n : ℝ) * ((n : ℝ) * ((if a = k then 1 else 0) - (if a + 1 = k then 1 else 0)) *
      ((n : ℝ) * ((if b = k then 1 else 0) - (if b + 1 = k then 1 else 0)))) =
      (n : ℝ) * ((if a = k then (1 : ℝ) else 0) * ((if b = k then 1 else 0) -
        (if b + 1 = k then 1 else 0)) - (if a + 1 = k then (1 : ℝ) else 0) *
        ((if b = k then 1 else 0) - (if b + 1 = k then 1 else 0))) := by
    intro k; field_simp
  simp only [e]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,
    hδ a (fun k => (if b = k then (1 : ℝ) else 0) - (if b + 1 = k then 1 else 0)) (by omega),
    hδ (a + 1) (fun k => (if b = k then (1 : ℝ) else 0) - (if b + 1 = k then 1 else 0)) (by omega)]
  congr 1
  by_cases h1 : a = b
  · subst h1; simp; norm_num
  · have h1' : b ≠ a := fun h => h1 h.symm
    by_cases h2 : b + 1 = a
    · have h3 : b ≠ a + 1 := by omega
      simp [h1, h1', h2, h3]
    · by_cases h3 : b = a + 1
      · simp [h1, h1', h2, h3]
      · have h4 : b + 1 ≠ a + 1 := by omega
        simp [h1, h1', h2, h3, h4]


/-! ### Spectral bounds -/

theorem spec_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (M : Matrix ι ι ℝ)
    (hherm : M.IsHermitian) (lo hi : ℝ)
    (hq : ∀ v : ι → ℝ, lo * ∑ i, v i ^ 2 ≤ ∑ i, v i * ∑ j, M i j * v j ∧
      ∑ i, v i * ∑ j, M i j * v j ≤ hi * ∑ i, v i ^ 2) :
    lo ≤ eigMin M ∧ eigMin M ≤ hi ∧ lo ≤ eigMax M ∧ eigMax M ≤ hi := by
  have hb : ∀ x ∈ spectrum ℝ M, lo ≤ x ∧ x ≤ hi := by
    intro x hx
    rw [hherm.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨j, rfl⟩ := hx
    have hw := hherm.mulVec_eigenvectorBasis j
    have hn : ∑ s, hherm.eigenvectorBasis j s ^ 2 = 1 := by
      have := (hherm.eigenvectorBasis).orthonormal.1 j
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
      simpa using this
    have hq' : ∑ s, hherm.eigenvectorBasis j s * ∑ s', M s s' * hherm.eigenvectorBasis j s' =
        hherm.eigenvalues j := by
      have : ∀ s, ∑ s', M s s' * hherm.eigenvectorBasis j s' =
          hherm.eigenvalues j * hherm.eigenvectorBasis j s := fun s => congrFun hw s
      simp only [this]
      have : ∑ s, hherm.eigenvectorBasis j s *
          (hherm.eigenvalues j * hherm.eigenvectorBasis j s) =
          hherm.eigenvalues j * ∑ s, hherm.eigenvectorBasis j s ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [this, hn, mul_one]
    have := hq (hherm.eigenvectorBasis j)
    rw [hq', hn, mul_one, mul_one] at this
    exact this
  obtain ⟨x0, hx0⟩ : (spectrum ℝ M).Nonempty := by
    rw [hherm.spectrum_real_eq_range_eigenvalues]; exact Set.range_nonempty _
  have hlo : BddBelow (spectrum ℝ M) := ⟨lo, fun x hx => (hb x hx).1⟩
  have hhi : BddAbove (spectrum ℝ M) := ⟨hi, fun x hx => (hb x hx).2⟩
  exact ⟨le_csInf ⟨x0, hx0⟩ fun x hx => (hb x hx).1, (csInf_le hlo hx0).trans (hb x0 hx0).2,
    (hb x0 hx0).1.trans (le_csSup hhi hx0), csSup_le ⟨x0, hx0⟩ fun x hx => (hb x hx).2⟩


lemma spec_in {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hherm : M.IsHermitian) (lo hi : ℝ)
    (hq : ∀ v : ι → ℝ, lo * ∑ i, v i ^ 2 ≤ ∑ i, v i * ∑ j, M i j * v j ∧
      ∑ i, v i * ∑ j, M i j * v j ≤ hi * ∑ i, v i ^ 2) :
    ∀ x ∈ spectrum ℝ M, lo ≤ x ∧ x ≤ hi := by
  intro x hx
  rw [hherm.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j, rfl⟩ := hx
  have hw := hherm.mulVec_eigenvectorBasis j
  have hn : ∑ s, hherm.eigenvectorBasis j s ^ 2 = 1 := by
    have := (hherm.eigenvectorBasis).orthonormal.1 j
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
    simpa using this
  have hq' : ∑ s, hherm.eigenvectorBasis j s * ∑ s', M s s' * hherm.eigenvectorBasis j s' =
      hherm.eigenvalues j := by
    have : ∀ s, ∑ s', M s s' * hherm.eigenvectorBasis j s' =
        hherm.eigenvalues j * hherm.eigenvectorBasis j s := fun s => congrFun hw s
    simp only [this]
    have : ∑ s, hherm.eigenvectorBasis j s *
        (hherm.eigenvalues j * hherm.eigenvectorBasis j s) =
        hherm.eigenvalues j * ∑ s, hherm.eigenvectorBasis j s ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    rw [this, hn, mul_one]
  have := hq (hherm.eigenvectorBasis j)
  rw [hq', hn, mul_one, mul_one] at this
  exact this

lemma T_spec (n : ℕ) (hn : 2 ≤ n) :
    1 / (n : ℝ) ≤ eigMin (T n) ∧ eigMin (T n) ≤ Real.pi ^ 2 * (1 / (n : ℝ)) ∧
      2 * (n : ℝ) ≤ eigMax (T n) ∧ eigMax (T n) ≤ 4 * (n : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hin := spec_in (T n) (T_symm n) (1 / n) (4 * n) fun v => ⟨quad_lower n hn v, quad_upper n hn v⟩
  have hbb : BddBelow (spectrum ℝ (T n)) := ⟨1 / n, fun x hx => (hin x hx).1⟩
  have hba : BddAbove (spectrum ℝ (T n)) := ⟨4 * n, fun x hx => (hin x hx).2⟩
  have i0 : Fin (n - 1) := ⟨0, by omega⟩
  -- the two eigenvectors
  have hθ1 : Real.sin (n * (Real.pi / n)) = 0 := by
    rw [mul_div_cancel₀ _ hnpos.ne']; exact Real.sin_pi
  have hθ2 : Real.sin (n * ((n - 1 : ℝ) * Real.pi / n)) = 0 := by
    rw [show (n : ℝ) * ((n - 1 : ℝ) * Real.pi / n) = ((n - 1 : ℕ) : ℝ) * Real.pi by
      push_cast [show 1 ≤ n by omega]; field_simp]
    exact Real.sin_nat_mul_pi _
  have hpi_n : 0 < Real.pi / n := div_pos Real.pi_pos hnpos
  have hpi_n' : Real.pi / n < Real.pi := by
    rw [div_lt_iff₀ hnpos]; nlinarith [Real.pi_pos, show (2 : ℝ) ≤ n by exact_mod_cast hn]
  have hv1 : (fun b : Fin (n - 1) => Real.sin (((b : ℕ) + 1 : ℕ) * (Real.pi / n))) ≠ 0 := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp only [Pi.zero_apply, zero_add, Nat.cast_one, one_mul] at this
    exact absurd this (Real.sin_pos_of_pos_of_lt_pi hpi_n hpi_n').ne'
  have hv2 : (fun b : Fin (n - 1) => Real.sin (((b : ℕ) + 1 : ℕ) * ((n - 1 : ℝ) * Real.pi / n))) ≠ 0 := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp only [Pi.zero_apply, zero_add, Nat.cast_one, one_mul] at this
    rw [show (n - 1 : ℝ) * Real.pi / n = Real.pi - Real.pi / n by field_simp, Real.sin_pi_sub] at this
    exact absurd this (Real.sin_pos_of_pos_of_lt_pi hpi_n hpi_n').ne'
  have hm1 := mem_spectrum_of_eig (T n) _ hv1 _ (T_eig n (Real.pi / n) hθ1)
  have hm2 := mem_spectrum_of_eig (T n) _ hv2 _ (T_eig n ((n - 1 : ℝ) * Real.pi / n) hθ2)
  have hne : (spectrum ℝ (T n)).Nonempty := ⟨_, hm1⟩
  refine ⟨le_csInf hne fun x hx => (hin x hx).1, ?_, ?_, csSup_le hne fun x hx => (hin x hx).2⟩
  · calc eigMin (T n) ≤ (n : ℝ) * (2 - 2 * Real.cos (Real.pi / n)) := csInf_le hbb hm1
      _ ≤ (n : ℝ) * ((Real.pi / n) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hnpos.le
          have := Real.one_sub_sq_div_two_le_cos (x := Real.pi / n)
          linarith
      _ = Real.pi ^ 2 * (1 / (n : ℝ)) := by field_simp
  · calc 2 * (n : ℝ) ≤ (n : ℝ) * (2 - 2 * Real.cos ((n - 1 : ℝ) * Real.pi / n)) := by
          rw [show (n - 1 : ℝ) * Real.pi / n = Real.pi - Real.pi / n by field_simp, Real.cos_pi_sub]
          have : 0 ≤ Real.cos (Real.pi / n) := by
            apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos])
            rw [div_le_div_iff₀ hnpos (by norm_num)]
            nlinarith [Real.pi_pos, show (2 : ℝ) ≤ n by exact_mod_cast hn]
          nlinarith
      _ ≤ eigMax (T n) := le_csSup hba hm2

/-! ### The 1D Laplacian -/

lemma wpartial_ae (n : ℕ) (m : Node 1 n) (i : Fin 1) :
    wpartialD 1 i (nodal 1 n m) =ᵐ[volume.restrict (openUnitCube 1)]
      fun x => deriv (hat n ((m 0 : ℕ) + 1)) (x 0) := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have h := weakDeriv_ae_eq (openUnitCube 1) (isOpen_cube 1) (Pi.single 0 1) (nodal 1 n m) _
    (hasWeakDeriv_lip (openUnitCube 1) (nodal 1 n m) (nodal1_lip n m) 0)
  refine h.trans (Filter.Eventually.of_forall fun x => ?_)
  exact lineDeriv1 n m x

lemma transfer1 (F : ℝ → ℝ) :
    ∫ x in openUnitCube 1, ∏ i, F (x i) = ∫ t in Set.Ioo (0 : ℝ) 1, F t := by
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)
  have hs : openUnitCube 1 = WithLp.ofLp ⁻¹' (Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [openUnitCube]
  rw [hs]
  refine (hm.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurableEmbedding
    (fun y : Fin 1 → ℝ => ∏ i, F (y i)) _).trans ?_
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (fun _ y => F y)]
  simp

lemma lap_entry (n : ℕ) (hn : 2 ≤ n) (m m' : Node 1 n) : lapMat 1 n m m' = T n (m 0) (m' 0) := by
  have h1 : lapMat 1 n m m' = ∫ x in openUnitCube 1,
      ∏ i, (deriv (hat n ((m 0 : ℕ) + 1)) (x i) * deriv (hat n ((m' 0 : ℕ) + 1)) (x i)) := by
    unfold lapMat
    refine integral_congr_ae ?_
    filter_upwards [wpartial_ae n m 0, wpartial_ae n m' 0] with x hx hx'
    rw [Fin.sum_univ_one, Fin.prod_univ_one, hx, hx']
  rw [h1, transfer1 (fun t => deriv (hat n ((m 0 : ℕ) + 1)) t * deriv (hat n ((m' 0 : ℕ) + 1)) t),
    int01 n hn _ _ (by have := (m 0).isLt; omega) (by have := (m' 0).isLt; omega)]
  unfold T
  set a := m 0
  set b := m' 0
  by_cases h1 : a = b
  · rw [if_pos h1, h1]
    have e1 : ¬ ((b : ℕ) + 1 = b) := by omega
    have e2 : ¬ ((b : ℕ) = b + 1) := by omega
    simp only [if_true, eq_false e1, eq_false e2, if_false]
    ring
  · rw [if_neg h1]
    have h1' : (a : ℕ) ≠ (b : ℕ) := fun h => h1 (Fin.ext h)
    by_cases h2 : (b : ℕ) + 1 = a
    · have h3 : (b : ℕ) ≠ (a : ℕ) + 1 := by omega
      rw [if_pos (Or.inl h2.symm)]
      simp only [eq_false h1', eq_true h2, eq_false h3, if_true, if_false]
      ring
    · by_cases h3 : (b : ℕ) = (a : ℕ) + 1
      · rw [if_pos (Or.inr h3)]
        simp only [eq_false h1', eq_false h2, eq_true h3, if_true, if_false]
        ring
      · have h2' : (a : ℕ) ≠ (b : ℕ) + 1 := fun h => h2 h.symm
        have h4 : ¬ ((a : ℕ) = (b : ℕ) + 1 ∨ (b : ℕ) = (a : ℕ) + 1) := by omega
        rw [if_neg h4]
        simp only [eq_false h1', eq_false h2, eq_false h3, if_false]
        ring

lemma spectrum_lap (n : ℕ) (hn : 2 ≤ n) : spectrum ℝ (lapMat 1 n) = spectrum ℝ (T n) := by
  let e : Node 1 n ≃ Fin (n - 1) := Equiv.funUnique (Fin 1) (Fin (n - 1))
  have h : lapMat 1 n = Matrix.reindexAlgEquiv ℝ ℝ e.symm (T n) := by
    ext m m'
    rw [lap_entry n hn]
    rfl
  rw [h, AlgEquiv.spectrum_eq]

end L2Aux

open L2Aux in
/-- **Lemma 2** (arXiv:2604.05098v2, p. 11). The minimum and maximum eigenvalues of the 1D
Laplacian `P^(1)` are `Θ(h)` and `Θ(1/h)`, and its condition number is `Θ((1/h)²)`, as
`h = 1/n → 0`. -/
theorem solution :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (1 / (n : ℝ)) ≤ eigMin (lapMat 1 n) ∧ eigMin (lapMat 1 n) ≤ C * (1 / (n : ℝ))) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (n : ℝ) ≤ eigMax (lapMat 1 n) ∧ eigMax (lapMat 1 n) ≤ C * (n : ℝ)) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (n : ℝ) ^ 2 ≤ condNum (lapMat 1 n) ∧ condNum (lapMat 1 n) ≤ C * (n : ℝ) ^ 2) := by
  have key : ∀ n : ℕ, 2 ≤ n → 1 / (n : ℝ) ≤ eigMin (lapMat 1 n) ∧
      eigMin (lapMat 1 n) ≤ Real.pi ^ 2 * (1 / (n : ℝ)) ∧
      2 * (n : ℝ) ≤ eigMax (lapMat 1 n) ∧ eigMax (lapMat 1 n) ≤ 4 * (n : ℝ) := by
    intro n hn
    have h := T_spec n hn
    simp only [eigMin, eigMax, spectrum_lap n hn] at h ⊢
    exact h
  refine ⟨⟨1, Real.pi ^ 2, one_pos, by positivity, 2, fun n hn => ?_⟩,
    ⟨2, 4, by norm_num, by norm_num, 2, fun n hn => ?_⟩,
    ⟨2 / Real.pi ^ 2, 4, by positivity, by norm_num, 2, fun n hn => ?_⟩⟩
  · obtain ⟨h1, h2, -, -⟩ := key n hn
    exact ⟨by linarith, h2⟩
  · obtain ⟨-, -, h3, h4⟩ := key n hn
    exact ⟨h3, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := key n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hmin : 0 < eigMin (lapMat 1 n) := lt_of_lt_of_le (by positivity) h1
    unfold condNum
    constructor
    · rw [le_div_iff₀ hmin]
      calc 2 / Real.pi ^ 2 * (n : ℝ) ^ 2 * eigMin (lapMat 1 n)
          ≤ 2 / Real.pi ^ 2 * (n : ℝ) ^ 2 * (Real.pi ^ 2 * (1 / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * (n : ℝ) := by field_simp
        _ ≤ eigMax (lapMat 1 n) := h3
    · rw [div_le_iff₀ hmin]
      calc eigMax (lapMat 1 n) ≤ 4 * (n : ℝ) := h4
        _ = 4 * (n : ℝ) ^ 2 * (1 / (n : ℝ)) := by field_simp
        _ ≤ 4 * (n : ℝ) ^ 2 * eigMin (lapMat 1 n) := mul_le_mul_of_nonneg_left h1 (by positivity)
