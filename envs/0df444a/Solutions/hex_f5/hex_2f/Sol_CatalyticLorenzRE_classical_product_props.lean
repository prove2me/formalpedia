-- Prove2me | solution 1 for CatalyticLorenzRE.classical_product_props
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T04:46:03.044655+00:00
-- url     : https://prove2.me/submissions/43d93549-4669-4817-be45-14e49accdcf7

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves

set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E32
section S1


variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def blk (F : Fin n → Matrix ι ι ℂ) : Matrix (ι × Fin n) (ι × Fin n) ℂ :=
  Matrix.of fun a b => if a.2 = b.2 then F a.2 a.1 b.1 else 0

lemma blk_mul (F G : Fin n → Matrix ι ι ℂ) : blk F * blk G = blk (fun x => F x * G x) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [blk, mul_apply, of_apply, Fintype.sum_prod_type]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp [hxy]

lemma blk_sub (F G : Fin n → Matrix ι ι ℂ) : blk F - blk G = blk (fun x => F x - G x) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [blk, Matrix.sub_apply, of_apply]
  split_ifs <;> simp

lemma blk_star (F : Fin n → Matrix ι ι ℂ) : (blk F)ᴴ = blk (fun x => (F x)ᴴ) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [blk, conjTranspose_apply, of_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy]

lemma blk_zero : blk (fun _ : Fin n => (0 : Matrix ι ι ℂ)) = 0 := by
  ext ⟨i, x⟩ ⟨j, y⟩; simp [blk]

lemma blk_trace (F : Fin n → Matrix ι ι ℂ) : (blk F).trace = ∑ x, (F x).trace := by
  simp only [trace, diag, blk, of_apply, Fintype.sum_prod_type]
  simp
  exact Finset.sum_comm

lemma blk_nonneg (F : Fin n → Matrix ι ι ℂ) (h : ∀ x, 0 ≤ F x) : 0 ≤ blk F := by
  have : ∀ x, ∃ B : Matrix ι ι ℂ, F x = star B * B := fun x =>
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h x)
  choose B hB using this
  rw [CStarAlgebra.nonneg_iff_eq_star_mul_self]
  refine ⟨blk B, ?_⟩
  rw [star_eq_conjTranspose, blk_star, blk_mul]
  congr 1
  funext x
  rw [hB x]; rfl

lemma blk_smul (c : ℂ) (F : Fin n → Matrix ι ι ℂ) : c • blk F = blk (fun x => c • F x) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [blk, Matrix.smul_apply, of_apply]
  split_ifs <;> simp

lemma blk_posPart (F : Fin n → Matrix ι ι ℂ) (h : ∀ x, IsSelfAdjoint (F x)) :
    (blk F)⁺ = blk (fun x => (F x)⁺) := by
  have h1 := CFC.posPart_negPart_unique (a := blk F) (b := blk (fun x => (F x)⁺))
    (c := blk (fun x => (F x)⁻)) ?_ ?_ (blk_nonneg _ (fun x => CFC.posPart_nonneg _))
    (blk_nonneg _ (fun x => CFC.negPart_nonneg _))
  · exact h1.1
  · rw [blk_sub]
    congr 1
    funext x
    exact (CFC.posPart_sub_negPart (F x) (h x)).symm
  · rw [blk_mul]
    simp only [CFC.posPart_mul_negPart]
    exact blk_zero

lemma posPart_cfc (M : Matrix ι ι ℂ) : cfc (fun x : ℝ => max x 0) M = M⁺ := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc]
  rfl


lemma sa_of (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (a b : ℝ) :
    IsSelfAdjoint (a • ρ - b • σ) := by
  have h1 : IsSelfAdjoint ρ := hρ.isHermitian
  have h2 : IsSelfAdjoint σ := hσ.isHermitian
  exact (IsSelfAdjoint.smul (star_trivial a) h1).sub (IsSelfAdjoint.smul (star_trivial b) h2)

lemma hockey_eq (A : Pair) (γ : ℝ) :
    A.hockey γ = ((A.ρ - (γ : ℂ) • A.σ)⁺).trace.re := by
  unfold Pair.hockey
  rw [posPart_cfc]

lemma trace_re_smul (r : ℝ) (N : Matrix ι ι ℂ) : (r • N).trace.re = r * N.trace.re := by
  rw [trace_smul]; simp

lemma tensor_hockey (A : Pair) (hA : A.IsState) (X : CPair) (hp : ∀ i, 0 ≤ X.p i)
    (hq : ∀ i, 0 ≤ X.q i) (γ : ℝ) (hγ : 0 ≤ γ) :
    (A.tensor X.toPair).hockey γ =
      ∑ x, if 0 < X.p x then X.p x * A.hockey (γ * X.q x / X.p x) else 0 := by
  have hρ : A.ρ.PosSemidef := hA.1.1
  have hσ : A.σ.PosSemidef := hA.2.1
  set F : Fin X.n → Matrix A.ι A.ι ℂ := fun x => X.p x • A.ρ - (γ * X.q x) • A.σ with hF
  have hM : kroneckerMap (· * ·) A.ρ (diagonal fun i => (X.p i : ℂ)) -
      (γ : ℂ) • kroneckerMap (· * ·) A.σ (diagonal fun i => (X.q i : ℂ)) = blk F := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [blk, hF, Matrix.sub_apply, Matrix.smul_apply,
      kroneckerMap_apply, of_apply, diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp [Complex.real_smul]; ring
    · simp [hxy]
  have h0 : (A.tensor X.toPair).hockey γ = ((blk F)⁺).trace.re := by
    rw [hockey_eq]
    exact congrArg (fun M => (M⁺).trace.re) hM
  rw [h0, blk_posPart F (fun x => sa_of _ _ hρ hσ _ _), blk_trace, Complex.re_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split_ifs with hpx
  · have : F x = X.p x • (A.ρ - ((γ * X.q x / X.p x : ℝ) : ℂ) • A.σ) := by
      simp only [hF]
      rw [smul_sub, Complex.coe_smul, smul_smul]
      congr 2
      field_simp
    rw [this, CFC.posPart_smul_of_nonneg (hp x), trace_re_smul, hockey_eq]
  · have hp0 : X.p x = 0 := le_antisymm (not_lt.1 hpx) (hp x)
    have hle : F x ≤ 0 := by
      simp only [hF, hp0, zero_smul, zero_sub, neg_nonpos]
      exact smul_nonneg (mul_nonneg hγ (hq x)) hσ.nonneg
    have := (CFC.posPart_eq_zero_iff (F x) (sa_of _ _ hρ hσ _ _)).2 hle
    rw [this]; simp


end S1


structure Adm (h : ℝ → ℝ) (R : ℝ) : Prop where
  hR : 0 < R
  h0 : h 0 = 1
  anti : AntitoneOn h (Set.Ici 0)
  conv : ConvexOn ℝ (Set.Ici 0) h
  lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → h a - h b ≤ b - a
  van : ∀ s : ℝ, R ≤ s → h s = 0

section approx
variable {h : ℝ → ℝ} {R : ℝ} (hA : Adm h R) (n : ℕ)

noncomputable def Dl (R : ℝ) (n : ℕ) : ℝ := R / ((n : ℝ) + 1)
noncomputable def sk (R : ℝ) (n : ℕ) (k : ℕ) : ℝ := (k : ℝ) * Dl R n
noncomputable def Hk (h : ℝ → ℝ) (R : ℝ) (n : ℕ) (k : ℕ) : ℝ := h (sk R n k)
noncomputable def Bk (h : ℝ → ℝ) (R : ℝ) (n : ℕ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else (Hk h R n (k - 1) - Hk h R n k) / Dl R n
noncomputable def mk (h : ℝ → ℝ) (R : ℝ) (n : ℕ) (k : ℕ) : ℝ := Bk h R n k - Bk h R n (k + 1)

include hA

lemma Dl_pos : 0 < Dl R n := div_pos hA.hR (by positivity)

lemma sk_nonneg (k : ℕ) : 0 ≤ sk R n k := by
  have := Dl_pos hA n
  unfold sk; positivity

lemma sk_succ (k : ℕ) : sk R n (k + 1) = sk R n k + Dl R n := by
  unfold sk; push_cast; ring

lemma sk_top : sk R n (n + 1) = R := by
  unfold sk Dl
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

lemma sk_mono {j k : ℕ} (hjk : j ≤ k) : sk R n j ≤ sk R n k := by
  have := Dl_pos hA n
  unfold sk
  have : (j : ℝ) ≤ k := by exact_mod_cast hjk
  nlinarith

lemma Hk_zero_of {k : ℕ} (hk : n + 1 ≤ k) : Hk h R n k = 0 := by
  apply hA.van
  have := sk_mono hA n hk
  have t := sk_top hA n
  linarith

lemma Hk_anti {j k : ℕ} (hjk : j ≤ k) : Hk h R n k ≤ Hk h R n j :=
  hA.anti (Set.mem_Ici.2 (sk_nonneg hA n j)) (Set.mem_Ici.2 (sk_nonneg hA n k)) (sk_mono hA n hjk)

lemma Hk_nonneg (k : ℕ) : 0 ≤ Hk h R n k := by
  have := Hk_anti hA n (le_max_left k (n + 1))
  have h2 := Hk_zero_of hA n (le_max_right k (n + 1))
  linarith

lemma Bk_succ (k : ℕ) : Bk h R n (k + 1) * Dl R n = Hk h R n k - Hk h R n (k + 1) := by
  have := Dl_pos hA n
  unfold Bk
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
  field_simp

lemma Bk_nonneg (k : ℕ) : 0 ≤ Bk h R n k := by
  have := Dl_pos hA n
  cases k with
  | zero => simp [Bk]
  | succ k =>
    have h1 := Bk_succ hA n k
    have h2 := Hk_anti hA n (Nat.le_succ k)
    by_contra hneg
    push Not at hneg
    nlinarith

lemma Bk_zero_top : Bk h R n (n + 2) = 0 := by
  have h1 := Bk_succ hA n (n + 1)
  rw [Hk_zero_of hA n (le_refl _), Hk_zero_of hA n (Nat.le_succ _)] at h1
  have := Dl_pos hA n
  have : Bk h R n (n + 1 + 1) * Dl R n = 0 := by simpa using h1
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · linarith

lemma Bk_top : Bk h R n (n + 1) = (Hk h R n n - 0) / Dl R n := by
  unfold Bk
  simp [Hk_zero_of hA n (le_refl (n + 1))]

lemma Bk_one_le : Bk h R n 1 ≤ 1 := by
  have := Dl_pos hA n
  have h1 := Bk_succ hA n 0
  have h2 := hA.lip (sk R n 0) (sk R n 1) (sk_nonneg hA n 0) (sk_mono hA n (Nat.zero_le 1))
  have h3 : sk R n 1 - sk R n 0 = Dl R n := by rw [sk_succ hA n 0]; ring
  unfold Hk at h1
  by_contra hneg
  push Not at hneg
  nlinarith

lemma Bk_anti (k : ℕ) : Bk h R n (k + 1) ≤ Bk h R n k := by
  have hD := Dl_pos hA n
  cases k with
  | zero => simpa [Bk] using Bk_one_le hA n
  | succ k =>
    have e1 := Bk_succ hA n k
    have e2 := Bk_succ hA n (k + 1)
    -- convexity at s_k, s_{k+1}, s_{k+2}
    have hc := hA.conv.2 (Set.mem_Ici.2 (sk_nonneg hA n k)) (Set.mem_Ici.2 (sk_nonneg hA n (k + 2)))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have hs : (1/2 : ℝ) • sk R n k + (1/2 : ℝ) • sk R n (k + 2) = sk R n (k + 1) := by
      rw [sk_succ hA n (k + 1), sk_succ hA n k]; simp only [smul_eq_mul]; ring
    rw [hs] at hc
    simp only [smul_eq_mul] at hc
    unfold Hk at e1 e2
    by_contra hneg
    push Not at hneg
    have : (Bk h R n (k + 1 + 1) - Bk h R n (k + 1)) * Dl R n > 0 := by nlinarith
    nlinarith

lemma mk_nonneg (k : ℕ) : 0 ≤ mk h R n k := by
  unfold mk; linarith [Bk_anti hA n k]

-- the key telescoping identity
lemma T_identity (γ : ℝ) : ∀ d i : ℕ, i + d = n + 2 → 1 ≤ i →
    ∑ j ∈ Finset.Ico i (n + 2), mk h R n j * (sk R n j - γ) =
      Hk h R n i + Bk h R n i * (sk R n i - γ) := by
  intro d
  induction d with
  | zero =>
    intro i hi hi1
    have : i = n + 2 := by omega
    subst this
    simp [Hk_zero_of hA n (by omega : n + 1 ≤ n + 2), Bk_zero_top hA n]
  | succ d ih =>
    intro i hi hi1
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < n + 2)]
    rw [ih (i + 1) (by omega) (by omega)]
    have e := Bk_succ hA n i
    have hs := sk_succ hA n i
    unfold mk
    rw [hs]
    linear_combination e

noncomputable def Xn (h : ℝ → ℝ) (R : ℝ) (n : ℕ) : CPair :=
  ⟨n + 2, fun j => mk h R n j * sk R n j, fun j => mk h R n j⟩

lemma sum_q : ∑ j : Fin (n + 2), mk h R n j = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => mk h R n j) (n + 2)]
  unfold mk
  rw [Finset.sum_range_sub' (fun k => Bk h R n k)]
  rw [Bk_zero_top hA n]
  simp [Bk]

lemma sum_p : ∑ j : Fin (n + 2), mk h R n j * sk R n j = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => mk h R n j * sk R n j) (n + 2)]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 2)]
  have h1 := T_identity hA n 0 (n + 1) 1 (by omega) le_rfl
  have e := Bk_succ hA n 0
  have hs1 : sk R n 1 = Dl R n := by rw [sk_succ hA n 0]; simp [sk]
  have hs0 : sk R n 0 = 0 := by simp [sk]
  simp only [sub_zero] at h1
  have hH0 : Hk h R n 0 = 1 := by simp only [Hk, hs0]; exact hA.h0
  have e' : Bk h R n 1 * Dl R n = Hk h R n 0 - Hk h R n 1 := e
  rw [hs0, mul_zero, zero_add, h1, hs1]
  linarith

lemma curve_eq (γ : ℝ) : (Xn h R n).curve γ = ∑ j ∈ Finset.range (n + 2),
    mk h R n j * max (sk R n j - γ) 0 := by
  unfold CPair.curve Xn
  simp only
  rw [Fin.sum_univ_eq_sum_range (fun j => max (mk h R n j * sk R n j - γ * mk h R n j) 0) (n + 2)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have := mk_nonneg hA n j
  rw [show mk h R n j * sk R n j - γ * mk h R n j = mk h R n j * (sk R n j - γ) by ring]
  rcases le_total (sk R n j - γ) 0 with h1 | h1
  · rw [max_eq_right h1, max_eq_right (by nlinarith)]; ring
  · rw [max_eq_left h1, max_eq_left (by positivity)]

lemma curve_close (γ : ℝ) (hγ : 0 ≤ γ) : |(Xn h R n).curve γ - h γ| ≤ Dl R n := by
  have hD := Dl_pos hA n
  rw [curve_eq hA]
  by_cases hR : R ≤ γ
  · rw [hA.van γ hR]
    have : ∑ j ∈ Finset.range (n + 2), mk h R n j * max (sk R n j - γ) 0 = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hj' : j ≤ n + 1 := by have := Finset.mem_range.1 hj; omega
      have := sk_mono hA n hj'
      have t := sk_top hA n
      rw [max_eq_right (by linarith)]; ring
    rw [this]; simpa using hD.le
  · push Not at hR
    set i := ⌊γ / Dl R n⌋₊ with hi
    have hq : 0 ≤ γ / Dl R n := div_nonneg hγ hD.le
    have hi1 : (i : ℝ) ≤ γ / Dl R n := Nat.floor_le hq
    have hi2 : γ / Dl R n < i + 1 := Nat.lt_floor_add_one _
    have hsi : sk R n i ≤ γ := by
      unfold sk; rwa [le_div_iff₀ hD] at hi1
    have hsi1 : γ < sk R n (i + 1) := by
      rw [sk_succ hA n i]; unfold sk; rw [div_lt_iff₀ hD] at hi2; linarith
    have hin : i ≤ n := by
      have : γ / Dl R n < (n : ℝ) + 1 := by
        rw [div_lt_iff₀ hD]; unfold Dl
        have : ((n:ℝ)+1) * (R/((n:ℝ)+1)) = R := by field_simp
        rw [this]; exact hR
      have : (i : ℝ) < n + 1 := lt_of_le_of_lt hi1 this
      have : i < n + 1 := by exact_mod_cast this
      omega
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun j => mk h R n j * max (sk R n j - γ) 0) (by omega : i + 1 ≤ n + 2)
    have hz : ∑ j ∈ Finset.range (i + 1), mk h R n j * max (sk R n j - γ) 0 = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hj' : j ≤ i := by have := Finset.mem_range.1 hj; omega
      have := sk_mono hA n hj'
      rw [max_eq_right (by linarith)]; ring
    have hT : ∑ j ∈ Finset.Ico (i + 1) (n + 2), mk h R n j * max (sk R n j - γ) 0 =
        Hk h R n (i + 1) + Bk h R n (i + 1) * (sk R n (i + 1) - γ) := by
      rw [← T_identity hA n γ (n + 2 - (i + 1)) (i + 1) (by omega) (by omega)]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' : i + 1 ≤ j := (Finset.mem_Ico.1 hj).1
      have := sk_mono hA n hj'
      rw [max_eq_left (by linarith)]
    rw [hz, zero_add] at hsplit
    rw [← hsplit, hT]
    have e := Bk_succ hA n i
    have hl := hA.lip (sk R n i) (sk R n (i + 1)) (sk_nonneg hA n i) (sk_mono hA n (Nat.le_succ i))
    have hss := sk_succ hA n i
    have hb := Bk_nonneg hA n (i + 1)
    have h1 : h γ ≤ Hk h R n i := hA.anti (Set.mem_Ici.2 (sk_nonneg hA n i)) (Set.mem_Ici.2 hγ) hsi
    have h2 : Hk h R n (i + 1) ≤ h γ :=
      hA.anti (Set.mem_Ici.2 hγ) (Set.mem_Ici.2 (sk_nonneg hA n (i + 1))) hsi1.le
    have hp1 : 0 ≤ sk R n (i + 1) - γ := by linarith
    have hp2 : sk R n (i + 1) - γ ≤ Dl R n := by linarith
    have hp3 : Bk h R n (i + 1) * (sk R n (i + 1) - γ) ≤ Bk h R n (i + 1) * Dl R n :=
      mul_le_mul_of_nonneg_left hp2 hb
    have hp4 : 0 ≤ Bk h R n (i + 1) * (sk R n (i + 1) - γ) := mul_nonneg hb hp1
    unfold Hk at *
    rw [abs_le]; constructor <;> linarith

lemma exists_seq : ∃ Xs : ℕ → CPair, ApproxSeq h R Xs := by
  refine ⟨fun n => Xn h R n, fun n => ?_, ?_⟩
  · refine ⟨⟨fun j => mul_nonneg (mk_nonneg hA n j) (sk_nonneg hA n j), sum_p hA n⟩,
      ⟨fun j => mk_nonneg hA n j, sum_q hA n⟩, fun j => ?_⟩
    show mk h R n j * sk R n j ≤ R * mk h R n j
    have h1 := mk_nonneg hA n j
    have h2 : sk R n j ≤ R := by
      have := sk_mono hA n (by have hj : (j : ℕ) < n + 2 := j.2; omega : (j : ℕ) ≤ n + 1)
      have t := sk_top hA n
      linarith [this]
    nlinarith
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (R / ε)
    refine ⟨N, fun n hn γ hγ => ?_⟩
    refine (curve_close hA n γ hγ).trans ?_
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : R / ε < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hε] at h1
    unfold Dl
    rw [div_le_iff₀ (by positivity)]
    linarith

end approx

lemma cp_eq (X Y : CPair) (hYp : ∀ y, 0 ≤ Y.p y) (hYq : ∀ y, 0 ≤ Y.q y) (hXq : ∀ x, 0 ≤ X.q x)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    cprodCl X.curve Y γ = ∑ y, ∑ x, max (X.p x * Y.p y - γ * (X.q x * Y.q y)) 0 := by
  unfold cprodCl
  refine Finset.sum_congr rfl (fun y _ => ?_)
  split_ifs with hy
  · unfold CPair.curve
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [mul_max_of_nonneg _ _ hy.le, mul_zero]
    congr 1
    field_simp
  · have : Y.p y = 0 := le_antisymm (not_lt.1 hy) (hYp y)
    refine (Finset.sum_eq_zero (fun x _ => ?_)).symm
    rw [this]
    exact max_eq_right (by nlinarith [mul_nonneg hγ (mul_nonneg (hXq x) (hYq y))])

lemma cp_symm (X Y : CPair) (hXp : ∀ y, 0 ≤ X.p y) (hXq : ∀ y, 0 ≤ X.q y)
    (hYp : ∀ y, 0 ≤ Y.p y) (hYq : ∀ y, 0 ≤ Y.q y) (γ : ℝ) (hγ : 0 ≤ γ) :
    cprodCl X.curve Y γ = cprodCl Y.curve X γ := by
  rw [cp_eq X Y hYp hYq hXq γ hγ, cp_eq Y X hXp hXq hYq γ hγ, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [mul_comm (X.p x), mul_comm (X.q x)]

lemma cp_bound (f g : ℝ → ℝ) (Y : CPair) (hYp : ∀ y, 0 ≤ Y.p y) (hYq : ∀ y, 0 ≤ Y.q y)
    (hs : ∑ y, Y.p y = 1) (γ : ℝ) (hγ : 0 ≤ γ) (δ : ℝ) (hfg : UnifClose f g δ) :
    |cprodCl f Y γ - cprodCl g Y γ| ≤ δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hfg 0 le_rfl)
  unfold cprodCl
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x, |(if 0 < Y.p x then Y.p x * f (γ * Y.q x / Y.p x) else 0) -
        (if 0 < Y.p x then Y.p x * g (γ * Y.q x / Y.p x) else 0)|
      ≤ ∑ x, Y.p x * δ := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        split_ifs with hx
        · rw [← mul_sub, abs_mul, abs_of_nonneg hx.le]
          exact mul_le_mul_of_nonneg_left
            (hfg _ (div_nonneg (mul_nonneg hγ (hYq x)) hx.le)) hx.le
        · simpa using mul_nonneg (hYp x) hδ
    _ = δ := by rw [← Finset.sum_mul, hs, one_mul]

lemma prodLimit (h : ℝ → ℝ) (X : CPair) (hX : X.IsFin) (γ : ℝ) (hγ : 0 ≤ γ) :
    ProdLimit h X.curve γ (cprodCl h X γ) := by
  intro R S Xs Ys hXs hYs
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := hXs.2 (ε / 3) (by positivity)
  obtain ⟨N2, hN2⟩ := hYs.2 (ε / 3) (by positivity)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_max_right _ _) hn)
  have xp := hXs.1 n
  have yp := hYs.1 n
  have a1 := cp_symm (Xs n) (Ys n) xp.1.1 xp.2.1.1 yp.1.1 yp.2.1.1 γ hγ
  have a2 := cp_bound (Ys n).curve X.curve (Xs n) xp.1.1 xp.2.1.1 xp.1.2 γ hγ _ h2
  have a3 := cp_symm X (Xs n) hX.1.1 hX.2.1.1 xp.1.1 xp.2.1.1 γ hγ
  have a4 := cp_bound (Xs n).curve h X hX.1.1 hX.2.1.1 hX.1.2 γ hγ _ h1
  rw [Real.dist_eq]
  rw [a3] at a2
  rw [a1]
  have := abs_sub_le (cprodCl (Ys n).curve (Xs n) γ) (cprodCl (Xs n).curve X γ) (cprodCl h X γ)
  linarith

lemma inLR_self (X : CPair) (hX : X.IsFin) : ∃ S : ℝ, X.InLR S := by
  refine ⟨∑ i, X.p i / X.q i, hX.1, hX.2.1, fun i => ?_⟩
  by_cases hq : X.q i = 0
  · simp [hq, hX.2.2 i hq]
  · have hqpos : 0 < X.q i := lt_of_le_of_ne (hX.2.1.1 i) (Ne.symm hq)
    have h1 : X.p i / X.q i ≤ ∑ j, X.p j / X.q j :=
      Finset.single_le_sum (f := fun j => X.p j / X.q j)
        (fun j _ => div_nonneg (hX.1.1 j) (hX.2.1.1 j)) (Finset.mem_univ i)
    rw [div_le_iff₀ hqpos] at h1
    linarith

lemma cprod_eq (h : ℝ → ℝ) (R : ℝ) (hA : Adm h R) (X : CPair) (hX : X.IsFin) (γ : ℝ)
    (hγ : 0 ≤ γ) : cprod h X.curve γ = cprodCl h X γ := by
  have hex : ∃ v, ProdLimit h X.curve γ v := ⟨_, prodLimit h X hX γ hγ⟩
  have hc : ProdLimit h X.curve γ hex.choose := hex.choose_spec
  have e : cprod h X.curve γ = hex.choose := by
    unfold cprod; exact dif_pos hex
  rw [e]
  obtain ⟨Xs, hXs⟩ := exists_seq hA
  obtain ⟨S, hS⟩ := inLR_self X hX
  have hY : ApproxSeq X.curve S (fun _ => X) :=
    ⟨fun _ => hS, fun ε hε => ⟨0, fun n _ γ _ => by simpa using hε.le⟩⟩
  exact tendsto_nhds_unique (hc R S Xs (fun _ => X) hXs hY)
    (prodLimit h X hX γ hγ R S Xs (fun _ => X) hXs hY)


section S3


variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma tr_re_nonneg (P Q : Matrix ι ι ℂ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) : 0 ≤ (P * Q).trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ
  have h1 : (P * (star B * B)).trace = (B * P * Bᴴ).trace := by
    rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have h2 : (B * P * Bᴴ).PosSemidef := (Matrix.nonneg_iff_posSemidef.1 hP).mul_mul_conjTranspose_same B
  rw [h1]
  exact (Complex.nonneg_iff.1 h2.trace_nonneg).1

/-- indicator projection -/
noncomputable def proj (N : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) N

lemma cont_fin (N : Matrix ι ι ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ N) :=
  (Matrix.finite_real_spectrum (A := N)).continuousOn f

lemma proj_nonneg (N : Matrix ι ι ℂ) (hN : IsSelfAdjoint N) : 0 ≤ proj N := by
  unfold proj
  apply cfc_nonneg
  intro x _
  split_ifs <;> norm_num

lemma proj_le_one (N : Matrix ι ι ℂ) (hN : IsSelfAdjoint N) : proj N ≤ 1 := by
  unfold proj
  have := cfc_le_algebraMap (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) 1 N
    (fun x _ => by split_ifs <;> norm_num) (cont_fin N _)
  simpa using this

lemma proj_mul (N : Matrix ι ι ℂ) (hN : IsSelfAdjoint N) : proj N * N = N⁺ := by
  unfold proj
  have hm := cfc_mul (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) (id : ℝ → ℝ) N
    (cont_fin N _) (cont_fin N _)
  rw [cfc_id ℝ N] at hm
  rw [← hm, ← posPart_cfc]
  apply cfc_congr
  intro x _
  by_cases hx : 0 < x
  · simp [hx, hx.le]
  · simp [hx, le_of_not_gt hx]


end S3

section S4
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma var_le (N : Matrix ι ι ℂ) (hN : IsSelfAdjoint N) (Λ : Matrix ι ι ℂ) (h0 : 0 ≤ Λ)
    (h1 : Λ ≤ 1) : (Λ * N).trace.re ≤ (N⁺).trace.re := by
  have e : N = N⁺ - N⁻ := (CFC.posPart_sub_negPart N hN).symm
  have a1 := tr_re_nonneg (1 - Λ) (N⁺) (sub_nonneg.2 h1) (CFC.posPart_nonneg N)
  have a2 := tr_re_nonneg Λ (N⁻) h0 (CFC.negPart_nonneg N)
  have : (Λ * N).trace = (Λ * N⁺).trace - (Λ * N⁻).trace := by
    conv_lhs => rw [e]
    rw [Matrix.mul_sub, trace_sub]
  rw [this, Complex.sub_re]
  rw [Matrix.sub_mul, trace_sub, Matrix.one_mul, Complex.sub_re] at a1
  linarith

lemma var_eq (N : Matrix ι ι ℂ) (hN : IsSelfAdjoint N) :
    ((proj N) * N).trace.re = (N⁺).trace.re := by
  rw [proj_mul N hN]

def IsEff (Λ : Matrix ι ι ℂ) : Prop := 0 ≤ Λ ∧ Λ ≤ 1

lemma saN (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (s : ℝ) :
    IsSelfAdjoint (ρ - (s : ℂ) • σ) := by
  have h1 : IsSelfAdjoint ρ := hρ.isHermitian
  have h2 : IsSelfAdjoint σ := hσ.isHermitian
  exact h1.sub (IsSelfAdjoint.smul (by unfold IsSelfAdjoint; rw [Complex.star_def]; exact Complex.conj_ofReal s) h2)

lemma lin (ρ σ Λ : Matrix ι ι ℂ) (s : ℝ) :
    (Λ * (ρ - (s : ℂ) • σ)).trace.re = (Λ * ρ).trace.re - s * (Λ * σ).trace.re := by
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, Matrix.mul_smul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

structure QOK (A : Pair) : Prop where
  rho : A.ρ.PosSemidef
  sig : A.σ.PosSemidef
  trr : A.ρ.trace = 1
  trs : A.σ.trace = 1

lemma hockey_ge (A : Pair) (hA : QOK A) (s : ℝ) (Λ : Matrix A.ι A.ι ℂ) (hΛ : IsEff Λ) :
    (Λ * A.ρ).trace.re - s * (Λ * A.σ).trace.re ≤ A.hockey s := by
  rw [← lin, hockey_eq]
  exact var_le _ (saN _ _ hA.rho hA.sig s) Λ hΛ.1 hΛ.2

lemma hockey_ex (A : Pair) (hA : QOK A) (s : ℝ) :
    ∃ Λ : Matrix A.ι A.ι ℂ, IsEff Λ ∧
      (Λ * A.ρ).trace.re - s * (Λ * A.σ).trace.re = A.hockey s := by
  refine ⟨proj (A.ρ - (s : ℂ) • A.σ), ⟨proj_nonneg _ (saN _ _ hA.rho hA.sig s),
    proj_le_one _ (saN _ _ hA.rho hA.sig s)⟩, ?_⟩
  rw [← lin, hockey_eq]
  exact var_eq _ (saN _ _ hA.rho hA.sig s)

lemma tr_le_one (A : Pair) (hA : QOK A) (Λ : Matrix A.ι A.ι ℂ) (hΛ : IsEff Λ) :
    0 ≤ (Λ * A.σ).trace.re ∧ (Λ * A.σ).trace.re ≤ 1 := by
  refine ⟨tr_re_nonneg _ _ hΛ.1 (Matrix.nonneg_iff_posSemidef.2 hA.sig), ?_⟩
  have := tr_re_nonneg (1 - Λ) A.σ (sub_nonneg.2 hΛ.2) (Matrix.nonneg_iff_posSemidef.2 hA.sig)
  rw [Matrix.sub_mul, trace_sub, Matrix.one_mul, Complex.sub_re, hA.trs] at this
  simp at this
  linarith

lemma hockey_zero (A : Pair) (hA : QOK A) : A.hockey 0 = 1 := by
  rw [hockey_eq]
  simp only [Complex.ofReal_zero, zero_smul, sub_zero]
  rw [(CFC.posPart_eq_self A.ρ).2 (Matrix.nonneg_iff_posSemidef.2 hA.rho), hA.trr]
  simp

lemma hockey_van (A : Pair) (hA : QOK A) (R : ℝ) (hR : A.ρ ≤ (R : ℂ) • A.σ) (s : ℝ) (hs : R ≤ s) :
    A.hockey s = 0 := by
  rw [hockey_eq]
  have : (A.ρ - (s : ℂ) • A.σ)⁺ = 0 := by
    rw [CFC.posPart_eq_zero_iff _ (saN _ _ hA.rho hA.sig s)]
    have h1 : ((s : ℂ) - R) • A.σ ≥ 0 := by
      have : ((s : ℂ) - R) = ((s - R : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.coe_smul]
      exact smul_nonneg (by linarith) (Matrix.nonneg_iff_posSemidef.2 hA.sig)
    have : A.ρ - (s : ℂ) • A.σ = (A.ρ - (R : ℂ) • A.σ) - ((s : ℂ) - R) • A.σ := by
      rw [sub_smul]; abel
    rw [this]
    have h2 : A.ρ - (R : ℂ) • A.σ ≤ 0 := sub_nonpos.2 hR
    exact sub_nonpos.2 (h2.trans h1)
  rw [this]; simp

lemma adm_hockey (A : Pair) (hA : QOK A) (R : ℝ) (hR0 : 0 < R) (hR : A.ρ ≤ (R : ℂ) • A.σ) :
    Adm A.hockey R := by
  refine ⟨hR0, hockey_zero A hA, ?_, ?_, ?_, fun s hs => hockey_van A hA R hR s hs⟩
  · intro x hx y hy hxy
    obtain ⟨Λ, hΛ, hE⟩ := hockey_ex A hA y
    have h1 := hockey_ge A hA x Λ hΛ
    have h2 := tr_le_one A hA Λ hΛ
    have : 0 ≤ (y - x) * (Λ * A.σ).trace.re := mul_nonneg (by linarith) h2.1
    linarith
  · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    obtain ⟨Λ, hΛ, hE⟩ := hockey_ex A hA (a • x + b • y)
    have h1 := hockey_ge A hA x Λ hΛ
    have h2 := hockey_ge A hA y Λ hΛ
    simp only [smul_eq_mul] at hE ⊢
    have e : (Λ * A.ρ).trace.re - (a * x + b * y) * (Λ * A.σ).trace.re =
        a * ((Λ * A.ρ).trace.re - x * (Λ * A.σ).trace.re) +
        b * ((Λ * A.ρ).trace.re - y * (Λ * A.σ).trace.re) := by
      have : (Λ * A.ρ).trace.re = (a + b) * (Λ * A.ρ).trace.re := by rw [hab, one_mul]
      nlinarith [this]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · intro a b ha hab
    obtain ⟨Λ, hΛ, hE⟩ := hockey_ex A hA a
    have h1 := hockey_ge A hA b Λ hΛ
    have h2 := tr_le_one A hA Λ hΛ
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 h2.2)]

lemma proj_idem (N : Matrix ι ι ℂ) : proj N * proj N = proj N := by
  unfold proj
  rw [← cfc_mul _ _ N (cont_fin N _) (cont_fin N _)]
  apply cfc_congr
  intro x _
  by_cases hx : 0 < x <;> simp [hx]

lemma proj_sa (N : Matrix ι ι ℂ) : IsSelfAdjoint (proj N) := cfc_predicate _ _

lemma le_trace (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) : ρ ≤ (ρ.trace.re) • (1 : Matrix ι ι ℂ) := by
  have hH := hρ.isHermitian
  have h1 := cfc_le_algebraMap (fun x : ℝ => x) (ρ.trace.re) ρ ?_ (cont_fin ρ _)
  · rw [cfc_id' ℝ ρ] at h1
    simpa [Algebra.algebraMap_eq_smul_one] using h1
  · intro x hx
    rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [hH.trace_eq_sum_eigenvalues]
    simp only [Complex.re_sum, RCLike.ofReal_re]
    exact Finset.single_le_sum (f := fun j => hH.eigenvalues j)
      (fun j _ => hρ.eigenvalues_nonneg j) (Finset.mem_univ i)

lemma proj_le_smul (σ : Matrix ι ι ℂ) (hσ : σ.PosSemidef) :
    ∃ r : ℝ, 0 ≤ r ∧ proj σ ≤ r • σ := by
  have hH := hσ.isHermitian
  refine ⟨∑ i, (hH.eigenvalues i)⁻¹, Finset.sum_nonneg (fun i _ => inv_nonneg.2 (hσ.eigenvalues_nonneg i)), ?_⟩
  set r := ∑ i, (hH.eigenvalues i)⁻¹ with hr
  have h0 : 0 ≤ cfc (fun x : ℝ => r * x - (if 0 < x then (1 : ℝ) else 0)) σ := by
    apply cfc_nonneg
    intro x hx
    rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have hi := hσ.eigenvalues_nonneg i
    by_cases hp : 0 < hH.eigenvalues i
    · have : (hH.eigenvalues i)⁻¹ ≤ r :=
        Finset.single_le_sum (f := fun j => (hH.eigenvalues j)⁻¹)
          (fun j _ => inv_nonneg.2 (hσ.eigenvalues_nonneg j)) (Finset.mem_univ i)
      rw [inv_le_iff_one_le_mul₀ hp] at this
      simp only [hp, if_true]; linarith
    · have : hH.eigenvalues i = 0 := le_antisymm (not_lt.1 hp) hi
      simp [this]
  have e : cfc (fun x : ℝ => r * x - (if 0 < x then (1 : ℝ) else 0)) σ = r • σ - proj σ := by
    unfold proj
    rw [cfc_sub _ _ σ (cont_fin σ _) (cont_fin σ _), cfc_const_mul r (fun x => x) σ (cont_fin σ _),
      cfc_id' ℝ σ]
  rw [e] at h0
  exact sub_nonneg.1 h0

lemma supp_bound (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hs : SuppLE ρ σ) : ∃ R : ℝ, 0 < R ∧ ρ ≤ (R : ℂ) • σ := by
  have hσs : IsSelfAdjoint σ := hσ.isHermitian
  have hσn : 0 ≤ σ := Matrix.nonneg_iff_posSemidef.2 hσ
  have hPσ : proj σ * σ = σ := by rw [proj_mul σ hσs]; exact (CFC.posPart_eq_self σ).2 hσn
  have hPρ : proj σ * ρ = ρ := by
    rw [Matrix.ext_iff_mulVec]
    intro v
    rw [← Matrix.mulVec_mulVec]
    obtain ⟨w, hw⟩ := hs ⟨v, rfl⟩
    have hw' : σ *ᵥ w = ρ *ᵥ v := hw
    rw [← hw', Matrix.mulVec_mulVec, hPσ]
  have hPh : (proj σ)ᴴ = proj σ := by
    have := (proj_sa σ).star_eq
    rwa [star_eq_conjTranspose] at this
  have hρP : ρ * proj σ = ρ := by
    have := congrArg Matrix.conjTranspose hPρ
    rwa [Matrix.conjTranspose_mul, hPh, hρ.isHermitian.eq] at this
  have hρPP : proj σ * ρ * (proj σ)ᴴ = ρ := by rw [hPh, hPρ, hρP]
  obtain ⟨r, hr0, hr⟩ := proj_le_smul σ hσ
  set c := ρ.trace.re with hc
  have hc0 : 0 ≤ c := (Complex.nonneg_iff.1 hρ.trace_nonneg).1
  have h1 : 0 ≤ c • (1 : Matrix ι ι ℂ) - ρ := sub_nonneg.2 (le_trace ρ hρ)
  have h2 := (Matrix.nonneg_iff_posSemidef.1 h1).mul_mul_conjTranspose_same (proj σ)
  rw [Matrix.mul_sub, Matrix.sub_mul, hρPP, hPh, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    proj_idem] at h2
  have h3 : ρ ≤ c • proj σ := sub_nonneg.1 (Matrix.nonneg_iff_posSemidef.2 h2)
  have h4 : c • proj σ ≤ c • (r • σ) := smul_le_smul_of_nonneg_left hr hc0
  have h5 : c • (r • σ) ≤ (c * r + 1) • σ := by
    rw [smul_smul]
    have : 0 ≤ (c * r + 1) • σ - (c * r) • σ := by
      rw [← sub_smul]; simpa using hσn
    exact sub_nonneg.1 this
  refine ⟨c * r + 1, by positivity, ?_⟩
  rw [Complex.coe_smul]
  exact h3.trans (h4.trans h5)

lemma main (A : Pair) (hA : A.IsQ) (X : CPair) (hX : X.IsFin) (γ : ℝ) (hγ : 0 ≤ γ) :
    (A.tensor X.toPair).hockey γ = cprodCl A.hockey X γ ∧
      cprod A.hockey X.curve γ = (A.tensor X.toPair).hockey γ := by
  have hQ : QOK A := ⟨hA.1.1.1, hA.1.2.1, hA.1.1.2, hA.1.2.2⟩
  obtain ⟨R, hR0, hR⟩ := supp_bound A.ρ A.σ hQ.rho hQ.sig hA.2
  have hadm := adm_hockey A hQ R hR0 hR
  have h1 : (A.tensor X.toPair).hockey γ = cprodCl A.hockey X γ :=
    tensor_hockey A hA.1 X hX.1.1 hX.2.1.1 γ hγ
  exact ⟨h1, by rw [cprod_eq A.hockey R hadm X hX γ hγ, h1]⟩

end S4


lemma posPart_cfc' {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    cfc (fun x : ℝ => max x 0) M = M⁺ := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc]
  rfl

lemma diag_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (h : ∀ i, 0 ≤ d i) :
    (0 : Matrix ι ι ℂ) ≤ diagonal (fun i => (d i : ℂ)) := by
  have : (diagonal (fun i => (d i : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [Complex.nonneg_iff]; simp [h i]
  exact this.nonneg

lemma diag_posPart {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    (diagonal (fun i => (d i : ℂ)))⁺ = diagonal (fun i => ((max (d i) 0 : ℝ) : ℂ)) := by
  have h1 := CFC.posPart_negPart_unique (a := diagonal (fun i => (d i : ℂ)))
    (b := diagonal (fun i => ((max (d i) 0 : ℝ) : ℂ)))
    (c := diagonal (fun i => ((max (-d i) 0 : ℝ) : ℂ))) ?_ ?_
    (diag_nonneg _ (fun i => le_max_right _ _)) (diag_nonneg _ (fun i => le_max_right _ _))
  · exact h1.1
  · ext i j
    simp only [Matrix.sub_apply, diagonal_apply]
    split_ifs with hij
    · rcases le_total (d i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; push_cast; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; push_cast; ring
    · simp
  · have : (fun i => ((max (d i) 0 : ℝ) : ℂ) * ((max (-d i) 0 : ℝ) : ℂ)) = fun _ => 0 := by
      funext i
      rcases le_total (d i) 0 with h | h
      · rw [max_eq_right h]; simp
      · rw [max_eq_right (by linarith : -d i ≤ 0)]; simp
    rw [diagonal_mul_diagonal, this]; exact diagonal_zero

lemma hockey_diag_gen (n : ℕ) (p q : Fin n → ℝ) (γ : ℝ) :
    (cfc (fun x : ℝ => max x 0)
      ((diagonal (fun i => (p i : ℂ)) : Matrix (Fin n) (Fin n) ℂ) -
        (γ : ℂ) • diagonal (fun i => (q i : ℂ)))).trace.re = ∑ i, max (p i - γ * q i) 0 := by
  rw [posPart_cfc']
  have this : (diagonal (fun i => (p i : ℂ)) : Matrix (Fin n) (Fin n) ℂ) -
        (γ : ℂ) • diagonal (fun i => (q i : ℂ)) = diagonal (fun i => ((p i - γ * q i : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply]
    split_ifs with h
    · simp
    · simp
  rw [this, diag_posPart, trace_diagonal, Complex.re_sum]
  simp

lemma hockey_toPair (X : CPair) (γ : ℝ) : X.toPair.hockey γ = X.curve γ :=
  hockey_diag_gen X.n X.p X.q γ

namespace Z
open Filter

def CP (X : CPair) : Prop := IsProb X.p ∧ IsProb X.q

lemma cp_of_inLR {R : ℝ} {X : CPair} (h : X.InLR R) : CP X := ⟨h.1, h.2.1⟩

lemma one_le_of_inLR {R : ℝ} {X : CPair} (h : X.InLR R) : 1 ≤ R := by
  have h1 : ∑ i, X.p i ≤ ∑ i, R * X.q i := Finset.sum_le_sum (fun i _ => h.2.2 i)
  rw [← Finset.mul_sum, h.1.2, h.2.1.2] at h1
  linarith

lemma sum_tens (X Y : CPair) (F : Fin (X.tensor Y).n → ℝ) :
    ∑ i, F i = ∑ x, ∑ y, F (finProdFinEquiv (x, y)) := by
  have := Equiv.sum_comp (finProdFinEquiv (m := X.n) (n := Y.n)) (F : Fin (X.n * Y.n) → ℝ)
  exact this.symm.trans (Fintype.sum_prod_type _)

lemma tensor_p (X Y : CPair) (x : Fin X.n) (y : Fin Y.n) :
    (X.tensor Y).p (finProdFinEquiv (x, y)) = X.p x * Y.p y := by
  simp [CPair.tensor]

lemma tensor_q (X Y : CPair) (x : Fin X.n) (y : Fin Y.n) :
    (X.tensor Y).q (finProdFinEquiv (x, y)) = X.q x * Y.q y := by
  simp [CPair.tensor]

lemma tensor_cp {X Y : CPair} (hX : CP X) (hY : CP Y) : CP (X.tensor Y) := by
  refine ⟨⟨fun i => ?_, ?_⟩, ⟨fun i => ?_, ?_⟩⟩
  · exact mul_nonneg (hX.1.1 _) (hY.1.1 _)
  · rw [sum_tens X Y]
    simp only [tensor_p]
    rw [← Finset.sum_mul_sum, hX.1.2, hY.1.2, one_mul]
  · exact mul_nonneg (hX.2.1 _) (hY.2.1 _)
  · rw [sum_tens X Y]
    simp only [tensor_q]
    rw [← Finset.sum_mul_sum, hX.2.2, hY.2.2, one_mul]

lemma tensor_inLR {R S : ℝ} {X Y : CPair} (hX : X.InLR R) (hY : Y.InLR S) :
    (X.tensor Y).InLR (R * S) := by
  have hc := tensor_cp (cp_of_inLR hX) (cp_of_inLR hY)
  refine ⟨hc.1, hc.2, fun i => ?_⟩
  show X.p (finProdFinEquiv.symm i).1 * Y.p (finProdFinEquiv.symm i).2 ≤
    R * S * (X.q (finProdFinEquiv.symm i).1 * Y.q (finProdFinEquiv.symm i).2)
  have h1 := hX.2.2 (finProdFinEquiv.symm i).1
  have h2 := hY.2.2 (finProdFinEquiv.symm i).2
  have hR : 0 ≤ R := by linarith [one_le_of_inLR hX]
  calc _ ≤ (R * X.q (finProdFinEquiv.symm i).1) * (S * Y.q (finProdFinEquiv.symm i).2) :=
        mul_le_mul h1 h2 (hY.1.1 _) (mul_nonneg hR (hX.2.1.1 _))
    _ = _ := by ring

lemma curve_tensor {X Y : CPair} (hX : CP X) (hY : CP Y) (γ : ℝ) (hγ : 0 ≤ γ) :
    (X.tensor Y).curve γ = cprodCl X.curve Y γ := by
  rw [cp_eq X Y hY.1.1 hY.2.1 hX.2.1 γ hγ]
  unfold CPair.curve
  rw [sum_tens X Y]
  simp only [tensor_p, tensor_q]
  rw [Finset.sum_comm]

lemma curve_adm {R : ℝ} {X : CPair} (hX : X.InLR R) : Adm X.curve R := by
  have hR1 := one_le_of_inLR hX
  have hp := hX.1.1
  have hq := hX.2.1.1
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · unfold CPair.curve
    simp only [zero_mul, sub_zero]
    rw [← hX.1.2]
    exact Finset.sum_congr rfl (fun i _ => max_eq_left (hp i))
  · intro a ha b hb hab
    unfold CPair.curve
    refine Finset.sum_le_sum (fun i _ => ?_)
    exact max_le_max (by nlinarith [hq i]) le_rfl
  · refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    unfold CPair.curve
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have e : X.p i - (a * x + b * y) * X.q i =
        a * (X.p i - x * X.q i) + b * (X.p i - y * X.q i) := by
      have : X.p i = a * X.p i + b * X.p i := by rw [← add_mul, hab, one_mul]
      nlinarith
    rw [e]
    have m1 := le_max_left (X.p i - x * X.q i) 0
    have m2 := le_max_left (X.p i - y * X.q i) 0
    have m3 := le_max_right (X.p i - x * X.q i) 0
    have m4 := le_max_right (X.p i - y * X.q i) 0
    refine max_le ?_ ?_
    · nlinarith
    · nlinarith
  · intro a b ha hab
    unfold CPair.curve
    rw [← Finset.sum_sub_distrib]
    calc ∑ i, (max (X.p i - a * X.q i) 0 - max (X.p i - b * X.q i) 0) ≤ ∑ i, (b - a) * X.q i := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have : max (X.p i - a * X.q i) 0 ≤ max (X.p i - b * X.q i) 0 + (b - a) * X.q i := by
            refine max_le ?_ ?_
            · have := le_max_left (X.p i - b * X.q i) 0
              nlinarith
            · have := le_max_right (X.p i - b * X.q i) 0
              nlinarith [mul_nonneg (sub_nonneg.2 hab) (hq i)]
          linarith
      _ = b - a := by rw [← Finset.mul_sum, hX.2.1.2, mul_one]
  · intro s hs
    unfold CPair.curve
    refine Finset.sum_eq_zero (fun i _ => max_eq_right ?_)
    have := hX.2.2 i
    nlinarith [hq i]

lemma UnifClose_symm' {f g : ℝ → ℝ} {δ : ℝ} (h : UnifClose f g δ) : UnifClose g f δ := fun γ hγ => by
  rw [abs_sub_comm]; exact h γ hγ

lemma cp_lip {X Y X' Y' : CPair} (hX : CP X) (hY : CP Y) (hX' : CP X') (hY' : CP Y') {a b : ℝ}
    (ha : UnifClose X.curve X'.curve a) (hb : UnifClose Y.curve Y'.curve b) (γ : ℝ)
    (hγ : 0 ≤ γ) :
    |cprodCl X.curve Y γ - cprodCl X'.curve Y' γ| ≤ a + b := by
  have h1 := cp_bound X.curve X'.curve Y hY.1.1 hY.2.1 hY.1.2 γ hγ a ha
  have h2 := cp_bound Y.curve Y'.curve X' hX'.1.1 hX'.2.1 hX'.1.2 γ hγ b hb
  have s1 := cp_symm X' Y hX'.1.1 hX'.2.1 hY.1.1 hY.2.1 γ hγ
  have s2 := cp_symm X' Y' hX'.1.1 hX'.2.1 hY'.1.1 hY'.2.1 γ hγ
  have := abs_sub_le (cprodCl X.curve Y γ) (cprodCl X'.curve Y γ) (cprodCl X'.curve Y' γ)
  have h3 : |cprodCl X'.curve Y γ - cprodCl X'.curve Y' γ| ≤ b := by
    rw [s1, s2]; exact h2
  linarith

lemma approx_close {h : ℝ → ℝ} {R R' : ℝ} {X X' : ℕ → CPair} (hX : ApproxSeq h R X)
    (hX' : ApproxSeq h R' X') (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, UnifClose (X n).curve (X' m).curve ε := by
  obtain ⟨N1, h1⟩ := hX.2 (ε / 2) (by positivity)
  obtain ⟨N2, h2⟩ := hX'.2 (ε / 2) (by positivity)
  refine ⟨max N1 N2, fun n hn m hm γ hγ => ?_⟩
  have a := h1 n (le_trans (le_max_left _ _) hn) γ hγ
  have b := h2 m (le_trans (le_max_right _ _) hm) γ hγ
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

lemma exists_limit {h k : ℝ → ℝ} {R S : ℝ} (hh : Adm h R) (hk : Adm k S) (γ : ℝ)
    (hγ : 0 ≤ γ) : ∃ v, ProdLimit h k γ v := by
  obtain ⟨X, hX⟩ := exists_seq hh
  obtain ⟨Y, hY⟩ := exists_seq hk
  have hc : CauchySeq (fun n => cprodCl (X n).curve (Y n) γ) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N1, h1⟩ := approx_close hX hX (ε / 3) (by positivity)
    obtain ⟨N2, h2⟩ := approx_close hY hY (ε / 3) (by positivity)
    refine ⟨max N1 N2, fun m hm n hn => ?_⟩
    have := cp_lip (cp_of_inLR (hX.1 m)) (cp_of_inLR (hY.1 m)) (cp_of_inLR (hX.1 n))
      (cp_of_inLR (hY.1 n)) (h1 m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn))
      (h2 m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)) γ hγ
    rw [Real.dist_eq]
    linarith
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v, fun R' S' X' Y' hX' hY' => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, h0⟩ := Metric.tendsto_atTop.1 hv (ε / 2) (by positivity)
  obtain ⟨N1, h1⟩ := approx_close hX hX' (ε / 4) (by positivity)
  obtain ⟨N2, h2⟩ := approx_close hY hY' (ε / 4) (by positivity)
  refine ⟨max N0 (max N1 N2), fun n hn => ?_⟩
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have e0 := h0 n hn0
  have e := cp_lip (cp_of_inLR (hX'.1 n)) (cp_of_inLR (hY'.1 n)) (cp_of_inLR (hX.1 n))
    (cp_of_inLR (hY.1 n)) (UnifClose_symm' (h1 n hn1 n hn1)) (UnifClose_symm' (h2 n hn2 n hn2)) γ hγ
  rw [Real.dist_eq] at e0 ⊢
  have := abs_sub_le (cprodCl (X' n).curve (Y' n) γ) (cprodCl (X n).curve (Y n) γ) v
  linarith

end Z

namespace Z
open Filter

lemma adm_of_tendsto (f : ℕ → ℝ → ℝ) (v : ℝ → ℝ) (R : ℝ) (hf : ∀ n, Adm (f n) R)
    (hv : ∀ γ, 0 ≤ γ → Tendsto (fun n => f n γ) atTop (nhds (v γ))) : Adm v R := by
  refine ⟨(hf 0).hR, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Tendsto (fun n => f n 0) atTop (nhds 1) :=
      tendsto_const_nhds.congr (fun n => ((hf n).h0).symm)
    exact tendsto_nhds_unique (hv 0 le_rfl) h1
  · intro x hx y hy hxy
    exact le_of_tendsto_of_tendsto (hv y hy) (hv x hx)
      (Eventually.of_forall fun n => (hf n).anti hx hy hxy)
  · refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    have hx' : (0:ℝ) ≤ x := hx
    have hy' : (0:ℝ) ≤ y := hy
    have hc : 0 ≤ a * x + b * y := by positivity
    have t2 := ((hv x hx').const_mul a).add ((hv y hy').const_mul b)
    exact le_of_tendsto_of_tendsto (hv _ hc) t2
      (Eventually.of_forall fun n => by
        have := (hf n).conv.2 hx hy ha hb hab
        simpa only [smul_eq_mul] using this)
  · intro a b ha hab
    have hb : 0 ≤ b := le_trans ha hab
    exact le_of_tendsto_of_tendsto ((hv a ha).sub (hv b hb)) tendsto_const_nhds
      (Eventually.of_forall fun n => (hf n).lip a b ha hab)
  · intro s hs
    have hs0 : 0 ≤ s := le_trans (hf 0).hR.le hs
    exact tendsto_nhds_unique (hv s hs0) (tendsto_const_nhds.congr (fun n => ((hf n).van s hs).symm))

lemma isAdm_of_adm {h : ℝ → ℝ} {R : ℝ} (hR : 1 ≤ R) (hA : Adm h R) : IsAdmissible h := by
  have hup : ∀ γ, 0 ≤ γ → h γ ≤ 1 := fun γ hγ => by
    have := hA.anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hγ) hγ
    rw [hA.h0] at this; exact this
  have hlo : ∀ γ, 0 ≤ γ → 0 ≤ h γ := fun γ hγ => by
    rcases le_total R γ with hRγ | hγR
    · rw [hA.van γ hRγ]
    · have := hA.anti (Set.mem_Ici.2 hγ) (Set.mem_Ici.2 (by linarith : (0:ℝ) ≤ R)) hγR
      rw [hA.van R le_rfl] at this; exact this
  refine ⟨fun γ hγ => ⟨hlo γ hγ, hup γ hγ⟩, hA.conv, hA.anti, ?_, hA.h0, R, hR, hA.van⟩
  refine LipschitzOnWith.of_dist_le_mul (fun a ha b hb => ?_)
  have ha' : (0:ℝ) ≤ a := ha
  have hb' : (0:ℝ) ≤ b := hb
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total a b with hab | hab
  · have h1 := hA.anti ha hb hab
    have h2 := hA.lip a b ha' hab
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have h1 := hA.anti hb ha hab
    have h2 := hA.lip b a hb' hab
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith

lemma adm_of_isAdm {h : ℝ → ℝ} {R : ℝ} (hh : IsAdmissible h) (hv : VanishesFrom h R) :
    Adm h R := by
  obtain ⟨_, hc, ha, hl, h0, _⟩ := hh
  refine ⟨?_, h0, ha, hc, fun a b ha' hab => ?_, hv⟩
  · by_contra hR
    have := hv 0 (by linarith)
    rw [h0] at this; exact one_ne_zero this
  · have hb : (0:ℝ) ≤ b := le_trans ha' hab
    have := hl.dist_le_mul a ha' b hb
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at this
    have h1 := ha ha' hb hab
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at this
    linarith

lemma isAdm_get {h : ℝ → ℝ} (hh : IsAdmissible h) : ∃ R, 1 ≤ R ∧ Adm h R := by
  obtain ⟨R, hR, hv⟩ := hh.2.2.2.2.2
  exact ⟨R, hR, adm_of_isAdm hh hv⟩

lemma prodLimit_cprod {h k : ℝ → ℝ} {R S : ℝ} (hh : Adm h R) (hk : Adm k S) (γ : ℝ)
    (hγ : 0 ≤ γ) : ProdLimit h k γ (cprod h k γ) := by
  have hex := exists_limit hh hk γ hγ
  have e : cprod h k γ = hex.choose := by
    unfold cprod; exact dif_pos hex
  rw [e]; exact hex.choose_spec

lemma tendsto_cprod {h k : ℝ → ℝ} {R S R' S' : ℝ} {X Y : ℕ → CPair} (hh : Adm h R)
    (hk : Adm k S) (hX : ApproxSeq h R' X) (hY : ApproxSeq k S' Y) (γ : ℝ) (hγ : 0 ≤ γ) :
    Tendsto (fun n => cprodCl (X n).curve (Y n) γ) atTop (nhds (cprod h k γ)) :=
  prodLimit_cprod hh hk γ hγ R' S' X Y hX hY

lemma unif_conv {h k : ℝ → ℝ} {R S R' S' : ℝ} {X Y : ℕ → CPair} (hh : Adm h R)
    (hk : Adm k S) (hX : ApproxSeq h R' X) (hY : ApproxSeq k S' Y) :
    UnifConv (fun n => cprodCl (X n).curve (Y n)) (cprod h k) := by
  intro ε hε
  obtain ⟨N1, h1⟩ := approx_close hX hX (ε / 2) (by positivity)
  obtain ⟨N2, h2⟩ := approx_close hY hY (ε / 2) (by positivity)
  refine ⟨max N1 N2, fun n hn γ hγ => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
  have t := (tendsto_cprod hh hk hX hY γ hγ)
  have t' : Tendsto (fun m => |cprodCl (X n).curve (Y n) γ - cprodCl (X m).curve (Y m) γ|)
      atTop (nhds |cprodCl (X n).curve (Y n) γ - cprod h k γ|) :=
    (tendsto_const_nhds.sub t).abs
  refine le_of_tendsto t' ?_
  filter_upwards [eventually_ge_atTop (max N1 N2)] with m hm
  have hm1 : N1 ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : N2 ≤ m := le_trans (le_max_right _ _) hm
  have := cp_lip (cp_of_inLR (hX.1 n)) (cp_of_inLR (hY.1 n)) (cp_of_inLR (hX.1 m))
    (cp_of_inLR (hY.1 m)) (h1 n hn1 m hm1) (h2 n hn2 m hm2) γ hγ
  linarith

lemma tendsto_cl {h k : ℝ → ℝ} {R S S' : ℝ} {Y : ℕ → CPair} (hh : Adm h R) (hk : Adm k S)
    (hY : ApproxSeq k S' Y) (γ : ℝ) (hγ : 0 ≤ γ) :
    Tendsto (fun n => cprodCl h (Y n) γ) atTop (nhds (cprod h k γ)) := by
  obtain ⟨X, hX⟩ := exists_seq hh
  have t := tendsto_cprod hh hk hX hY γ hγ
  rw [Metric.tendsto_atTop] at t ⊢
  intro ε hε
  obtain ⟨N1, h1⟩ := hX.2 (ε / 2) (by positivity)
  obtain ⟨N2, h2⟩ := t (ε / 2) (by positivity)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
  have a := cp_bound h (X n).curve (Y n) (hY.1 n).1.1 (hY.1 n).2.1.1 (hY.1 n).1.2 γ hγ (ε / 2)
    (UnifClose_symm' (h1 n hn1))
  have b := h2 n hn2
  rw [Real.dist_eq] at b ⊢
  have := abs_sub_le (cprodCl h (Y n) γ) (cprodCl (X n).curve (Y n) γ) (cprod h k γ)
  linarith

lemma cprod_adm {h k : ℝ → ℝ} {R S : ℝ} (hh : Adm h R) (hk : Adm k S) :
    Adm (cprod h k) (R * S) := by
  obtain ⟨X, hX⟩ := exists_seq hh
  obtain ⟨Y, hY⟩ := exists_seq hk
  refine adm_of_tendsto (fun n γ => ((X n).tensor (Y n)).curve γ) _ (R * S)
    (fun n => curve_adm (tensor_inLR (hX.1 n) (hY.1 n))) (fun γ hγ => ?_)
  refine (tendsto_cprod hh hk hX hY γ hγ).congr (fun n => ?_)
  exact (curve_tensor (cp_of_inLR (hX.1 n)) (cp_of_inLR (hY.1 n)) γ hγ).symm

lemma cprod_comm {h k : ℝ → ℝ} {R S : ℝ} (hh : Adm h R) (hk : Adm k S) (γ : ℝ)
    (hγ : 0 ≤ γ) : cprod h k γ = cprod k h γ := by
  obtain ⟨X, hX⟩ := exists_seq hh
  obtain ⟨Y, hY⟩ := exists_seq hk
  have t1 := tendsto_cprod hh hk hX hY γ hγ
  have t2 := tendsto_cprod hk hh hY hX γ hγ
  refine tendsto_nhds_unique t1 (t2.congr (fun n => ?_))
  exact cp_symm (Y n) (X n) (hY.1 n).1.1 (hY.1 n).2.1.1 (hX.1 n).1.1 (hX.1 n).2.1.1 γ hγ

lemma assoc_eq {X Y Z : CPair} (hX : CP X) (hY : CP Y) (hZ : CP Z) (γ : ℝ) (hγ : 0 ≤ γ) :
    cprodCl (X.tensor Y).curve Z γ = cprodCl X.curve (Y.tensor Z) γ := by
  have hW := tensor_cp hX hY
  have hV := tensor_cp hY hZ
  rw [cp_eq (X.tensor Y) Z hZ.1.1 hZ.2.1 hW.2.1 γ hγ,
    cp_eq X (Y.tensor Z) hV.1.1 hV.2.1 hX.2.1 γ hγ]
  have e1 : ∀ z, ∑ i, max ((X.tensor Y).p i * Z.p z - γ * ((X.tensor Y).q i * Z.q z)) 0 =
      ∑ x, ∑ y, max (X.p x * (Y.p y * Z.p z) - γ * (X.q x * (Y.q y * Z.q z))) 0 := by
    intro z
    rw [sum_tens X Y]
    simp only [tensor_p, tensor_q, mul_assoc]
  have e2 : ∑ j, ∑ x, max (X.p x * (Y.tensor Z).p j - γ * (X.q x * (Y.tensor Z).q j)) 0 =
      ∑ y, ∑ z, ∑ x, max (X.p x * (Y.p y * Z.p z) - γ * (X.q x * (Y.q y * Z.q z))) 0 := by
    rw [sum_tens Y Z]
    simp only [tensor_p, tensor_q]
  simp only [e1]
  rw [e2]
  calc _ = ∑ z, ∑ y, ∑ x, max (X.p x * (Y.p y * Z.p z) - γ * (X.q x * (Y.q y * Z.q z))) 0 :=
        Finset.sum_congr rfl (fun z _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

end Z

namespace Z
open Filter

lemma cprod_assoc {h k l : ℝ → ℝ} {R S T : ℝ} (hh : Adm h R) (hk : Adm k S) (hl : Adm l T)
    (γ : ℝ) (hγ : 0 ≤ γ) : cprod (cprod h k) l γ = cprod h (cprod k l) γ := by
  obtain ⟨X, hX⟩ := exists_seq hh
  obtain ⟨Y, hY⟩ := exists_seq hk
  obtain ⟨Z, hZ⟩ := exists_seq hl
  have hhk := cprod_adm hh hk
  have hkl := cprod_adm hk hl
  have hW : ApproxSeq (cprod h k) (R * S) (fun n => (X n).tensor (Y n)) := by
    refine ⟨fun n => tensor_inLR (hX.1 n) (hY.1 n), fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := unif_conv hh hk hX hY ε hε
    refine ⟨N, fun n hn γ hγ => ?_⟩
    show |((X n).tensor (Y n)).curve γ - cprod h k γ| ≤ ε
    rw [curve_tensor (cp_of_inLR (hX.1 n)) (cp_of_inLR (hY.1 n)) γ hγ]
    exact hN n hn γ hγ
  have hV : ApproxSeq (cprod k l) (S * T) (fun n => (Y n).tensor (Z n)) := by
    refine ⟨fun n => tensor_inLR (hY.1 n) (hZ.1 n), fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := unif_conv hk hl hY hZ ε hε
    refine ⟨N, fun n hn γ hγ => ?_⟩
    show |((Y n).tensor (Z n)).curve γ - cprod k l γ| ≤ ε
    rw [curve_tensor (cp_of_inLR (hY.1 n)) (cp_of_inLR (hZ.1 n)) γ hγ]
    exact hN n hn γ hγ
  have t1 := tendsto_cprod hhk hl hW hZ γ hγ
  have t2 := tendsto_cprod hh hkl hX hV γ hγ
  refine tendsto_nhds_unique t1 (t2.congr (fun n => ?_))
  exact (assoc_eq (cp_of_inLR (hX.1 n)) (cp_of_inLR (hY.1 n)) (cp_of_inLR (hZ.1 n)) γ hγ).symm

lemma adm_comb {h h' : ℝ → ℝ} {R R' : ℝ} (hh : Adm h R) (hh' : Adm h' R') {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : Adm (fun x => (1 - t) * h x + t * h' x) (max R R') := by
  obtain ⟨ht0, ht1⟩ := ht
  have hs : 0 ≤ 1 - t := by linarith
  refine ⟨lt_max_of_lt_left hh.hR, by simp [hh.h0, hh'.h0], ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have a := hh.anti hx hy hxy
    have b := hh'.anti hx hy hxy
    beta_reduce
    nlinarith [mul_le_mul_of_nonneg_left a hs, mul_le_mul_of_nonneg_left b ht0]
  · refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    have c1 := hh.conv.2 hx hy ha hb hab
    have c2 := hh'.conv.2 hx hy ha hb hab
    simp only [smul_eq_mul] at c1 c2
    nlinarith [mul_le_mul_of_nonneg_left c1 hs, mul_le_mul_of_nonneg_left c2 ht0]
  · intro a b ha hab
    have c1 := hh.lip a b ha hab
    have c2 := hh'.lip a b ha hab
    beta_reduce
    nlinarith [mul_le_mul_of_nonneg_left c1 hs, mul_le_mul_of_nonneg_left c2 ht0]
  · intro s hs'
    beta_reduce
    rw [hh.van s (le_trans (le_max_left _ _) hs'), hh'.van s (le_trans (le_max_right _ _) hs')]
    ring

lemma cprodCl_comb (h h' : ℝ → ℝ) (t : ℝ) (Y : CPair) (γ : ℝ) :
    cprodCl (fun x => (1 - t) * h x + t * h' x) Y γ =
      (1 - t) * cprodCl h Y γ + t * cprodCl h' Y γ := by
  unfold cprodCl
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : 0 < Y.p x
  · simp only [hx, if_true]; ring
  · simp only [hx, if_false]; ring

lemma affine_left {h h' k : ℝ → ℝ} {R R' S : ℝ} (hh : Adm h R) (hh' : Adm h' R')
    (hk : Adm k S) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (γ : ℝ) (hγ : 0 ≤ γ) :
    cprod (fun x => (1 - t) * h x + t * h' x) k γ =
      (1 - t) * cprod h k γ + t * cprod h' k γ := by
  obtain ⟨Y, hY⟩ := exists_seq hk
  have hc := adm_comb hh hh' ht
  have t1 := tendsto_cl hc hk hY γ hγ
  have t2 := (((tendsto_cl hh hk hY γ hγ).const_mul (1 - t)).add
    ((tendsto_cl hh' hk hY γ hγ).const_mul t))
  exact tendsto_nhds_unique t1 (t2.congr (fun n => (cprodCl_comb h h' t (Y n) γ).symm))

lemma cprodCl_mono {f g : ℝ → ℝ} (hfg : ∀ γ, 0 ≤ γ → f γ ≤ g γ) (Y : CPair)
    (hYq : ∀ y, 0 ≤ Y.q y) (γ : ℝ) (hγ : 0 ≤ γ) : cprodCl f Y γ ≤ cprodCl g Y γ := by
  unfold cprodCl
  refine Finset.sum_le_sum (fun x _ => ?_)
  by_cases hx : 0 < Y.p x
  · simp only [hx, if_true]
    exact mul_le_mul_of_nonneg_left (hfg _ (div_nonneg (mul_nonneg hγ (hYq x)) hx.le)) hx.le
  · simp only [hx, if_false, le_refl]

lemma cprod_mono {h h' k : ℝ → ℝ} {R R' S : ℝ} (hh : Adm h R) (hh' : Adm h' R')
    (hk : Adm k S) (hle : ∀ γ, 0 ≤ γ → h' γ ≤ h γ) (γ : ℝ) (hγ : 0 ≤ γ) :
    cprod h' k γ ≤ cprod h k γ := by
  obtain ⟨Y, hY⟩ := exists_seq hk
  exact le_of_tendsto_of_tendsto (tendsto_cl hh' hk hY γ hγ) (tendsto_cl hh hk hY γ hγ)
    (Eventually.of_forall fun n => cprodCl_mono hle (Y n) (hY.1 n).2.1.1 γ hγ)

lemma le_supNorm (f : ℝ → ℝ) (B : ℝ) (hB : ∀ γ, 0 ≤ γ → |f γ| ≤ B) (γ : ℝ) (hγ : 0 ≤ γ) :
    |f γ| ≤ supNorm f := by
  unfold supNorm
  exact le_ciSup (f := fun x : Set.Ici (0 : ℝ) => |f x|)
    ⟨B, by rintro _ ⟨x, rfl⟩; exact hB x x.2⟩ ⟨γ, hγ⟩

lemma supNorm_le (f : ℝ → ℝ) (c : ℝ) (hc : ∀ γ, 0 ≤ γ → |f γ| ≤ c) : supNorm f ≤ c := by
  unfold supNorm
  haveI : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, Set.mem_Ici.2 le_rfl⟩⟩
  exact ciSup_le (fun x => hc x x.2)

lemma cprod_lip {h h' k k' : ℝ → ℝ} {R R' S S' : ℝ} (hh : Adm h R) (hh' : Adm h' R')
    (hk : Adm k S) (hk' : Adm k' S') {d1 d2 : ℝ} (h1 : ∀ γ, 0 ≤ γ → |h γ - h' γ| ≤ d1)
    (h2 : ∀ γ, 0 ≤ γ → |k γ - k' γ| ≤ d2) (γ : ℝ) (hγ : 0 ≤ γ) :
    |cprod h k γ - cprod h' k' γ| ≤ d1 + d2 := by
  obtain ⟨X, hX⟩ := exists_seq hh
  obtain ⟨X', hX'⟩ := exists_seq hh'
  obtain ⟨Y, hY⟩ := exists_seq hk
  obtain ⟨Y', hY'⟩ := exists_seq hk'
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨N1, e1⟩ := hX.2 (ε / 4) (by positivity)
  obtain ⟨N2, e2⟩ := hX'.2 (ε / 4) (by positivity)
  obtain ⟨N3, e3⟩ := hY.2 (ε / 4) (by positivity)
  obtain ⟨N4, e4⟩ := hY'.2 (ε / 4) (by positivity)
  have t1 := tendsto_cprod hh hk hX hY γ hγ
  have t2 := tendsto_cprod hh' hk' hX' hY' γ hγ
  have t3 : Tendsto (fun n => |cprodCl (X n).curve (Y n) γ - cprodCl (X' n).curve (Y' n) γ|)
      atTop (nhds |cprod h k γ - cprod h' k' γ|) := (t1.sub t2).abs
  refine le_of_tendsto t3 ?_
  filter_upwards [eventually_ge_atTop (max (max N1 N2) (max N3 N4))] with n hn
  have n1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have n2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have n3 : N3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have n4 : N4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have ha : UnifClose (X n).curve (X' n).curve (d1 + ε / 2) := by
    intro g hg
    have a1 := e1 n n1 g hg
    have a2 := e2 n n2 g hg
    have a3 := h1 g hg
    rw [abs_le] at a1 a2 a3 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have hb : UnifClose (Y n).curve (Y' n).curve (d2 + ε / 2) := by
    intro g hg
    have a1 := e3 n n3 g hg
    have a2 := e4 n n4 g hg
    have a3 := h2 g hg
    rw [abs_le] at a1 a2 a3 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have := cp_lip (cp_of_inLR (hX.1 n)) (cp_of_inLR (hY.1 n)) (cp_of_inLR (hX'.1 n))
    (cp_of_inLR (hY'.1 n)) ha hb γ hγ
  linarith

lemma toPair_isState (X : CPair) (hp : IsProb X.p) (hq : IsProb X.q) : X.toPair.IsState := by
  have key : ∀ d : Fin X.n → ℝ, IsProb d → IsDensity (diagonal (fun i => (d i : ℂ))) := by
    intro d hd
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_diagonal_iff]
      intro i
      rw [Complex.nonneg_iff]; simp [hd.1 i]
    · rw [Matrix.trace_diagonal]
      have := hd.2
      exact_mod_cast this
  exact ⟨key X.p hp, key X.q hq⟩

end Z

theorem props_all :
    (∀ X Y : CPair, X.IsFin → Y.IsFin → ∀ γ : ℝ, 0 ≤ γ →
      cprod X.curve Y.curve γ = (X.toPair.tensor Y.toPair).hockey γ) ∧
    (∀ h k : ℝ → ℝ, IsAdmissible h → IsAdmissible k → ∀ (R S : ℝ) (X Y : ℕ → CPair),
      ApproxSeq h R X → ApproxSeq k S Y →
        UnifConv (fun n => cprodCl (X n).curve (Y n)) (cprod h k)) ∧
    (∀ h k : ℝ → ℝ, IsAdmissible h → IsAdmissible k → IsAdmissible (cprod h k)) ∧
    (∀ h k : ℝ → ℝ, IsAdmissible h → IsAdmissible k →
      ∀ γ : ℝ, 0 ≤ γ → cprod h k γ = cprod k h γ) ∧
    (∀ h k l : ℝ → ℝ, IsAdmissible h → IsAdmissible k → IsAdmissible l →
      ∀ γ : ℝ, 0 ≤ γ → cprod (cprod h k) l γ = cprod h (cprod k l) γ) ∧
    (∀ h h' k : ℝ → ℝ, IsAdmissible h → IsAdmissible h' → IsAdmissible k →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ γ : ℝ, 0 ≤ γ →
        cprod (fun x => (1 - t) * h x + t * h' x) k γ =
            (1 - t) * cprod h k γ + t * cprod h' k γ ∧
          cprod k (fun x => (1 - t) * h x + t * h' x) γ =
            (1 - t) * cprod k h γ + t * cprod k h' γ) ∧
    (∀ h h' k : ℝ → ℝ, IsAdmissible h → IsAdmissible h' → IsAdmissible k →
      (∀ γ : ℝ, 0 ≤ γ → h' γ ≤ h γ) →
        ∀ γ : ℝ, 0 ≤ γ → cprod h' k γ ≤ cprod h k γ ∧ cprod k h' γ ≤ cprod k h γ) ∧
    (∀ h h' k k' : ℝ → ℝ, IsAdmissible h → IsAdmissible h' → IsAdmissible k →
      IsAdmissible k' →
        supNorm (fun γ => cprod h k γ - cprod h' k' γ) ≤
          supNorm (fun γ => h γ - h' γ) + supNorm (fun γ => k γ - k' γ)) ∧
    (∀ (h k : ℝ → ℝ) (R S : ℝ), IsAdmissible h → IsAdmissible k → VanishesFrom h R →
      VanishesFrom k S → VanishesFrom (cprod h k) (R * S)) ∧
    (∀ h : ℝ → ℝ, IsAdmissible h → ∀ Y : CPair, Y.IsFin →
      ∀ γ : ℝ, 0 ≤ γ → cprod h Y.curve γ = cprodCl h Y γ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y hX hY γ hγ
    obtain ⟨R, hR⟩ := inLR_self X hX
    have hA := Z.curve_adm hR
    rw [cprod_eq X.curve R hA Y hY γ hγ]
    have hst := Z.toPair_isState X hX.1 hX.2.1
    have := tensor_hockey X.toPair hst Y hY.1.1 hY.2.1.1 γ hγ
    rw [this]
    unfold cprodCl
    simp only [hockey_toPair]
  · intro h k hh hk R S X Y hX hY
    obtain ⟨R0, _, hh'⟩ := Z.isAdm_get hh
    obtain ⟨S0, _, hk'⟩ := Z.isAdm_get hk
    exact Z.unif_conv hh' hk' hX hY
  · intro h k hh hk
    obtain ⟨R0, hR0, hh'⟩ := Z.isAdm_get hh
    obtain ⟨S0, hS0, hk'⟩ := Z.isAdm_get hk
    exact Z.isAdm_of_adm (one_le_mul_of_one_le_of_one_le hR0 hS0) (Z.cprod_adm hh' hk')
  · intro h k hh hk γ hγ
    obtain ⟨R0, _, hh'⟩ := Z.isAdm_get hh
    obtain ⟨S0, _, hk'⟩ := Z.isAdm_get hk
    exact Z.cprod_comm hh' hk' γ hγ
  · intro h k l hh hk hl γ hγ
    obtain ⟨R0, _, hh'⟩ := Z.isAdm_get hh
    obtain ⟨S0, _, hk'⟩ := Z.isAdm_get hk
    obtain ⟨T0, _, hl'⟩ := Z.isAdm_get hl
    exact Z.cprod_assoc hh' hk' hl' γ hγ
  · intro h h' k hh hh' hk t ht γ hγ
    obtain ⟨R0, _, hh1⟩ := Z.isAdm_get hh
    obtain ⟨R1, _, hh2⟩ := Z.isAdm_get hh'
    obtain ⟨S0, _, hk'⟩ := Z.isAdm_get hk
    have hc := Z.adm_comb hh1 hh2 ht
    refine ⟨Z.affine_left hh1 hh2 hk' ht γ hγ, ?_⟩
    rw [Z.cprod_comm hk' hc γ hγ, Z.cprod_comm hk' hh1 γ hγ, Z.cprod_comm hk' hh2 γ hγ]
    exact Z.affine_left hh1 hh2 hk' ht γ hγ
  · intro h h' k hh hh' hk hle γ hγ
    obtain ⟨R0, _, hh1⟩ := Z.isAdm_get hh
    obtain ⟨R1, _, hh2⟩ := Z.isAdm_get hh'
    obtain ⟨S0, _, hk'⟩ := Z.isAdm_get hk
    refine ⟨Z.cprod_mono hh1 hh2 hk' hle γ hγ, ?_⟩
    rw [Z.cprod_comm hk' hh2 γ hγ, Z.cprod_comm hk' hh1 γ hγ]
    exact Z.cprod_mono hh1 hh2 hk' hle γ hγ
  · intro h h' k k' hh hh' hk hk'
    obtain ⟨R0, _, hh1⟩ := Z.isAdm_get hh
    obtain ⟨R1, _, hh2⟩ := Z.isAdm_get hh'
    obtain ⟨S0, _, hk1⟩ := Z.isAdm_get hk
    obtain ⟨S1, _, hk2⟩ := Z.isAdm_get hk'
    have b1 : ∀ γ, 0 ≤ γ → |h γ - h' γ| ≤ 1 := fun γ hγ => by
      have a := hh.1 γ hγ
      have b := hh'.1 γ hγ
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    have b2 : ∀ γ, 0 ≤ γ → |k γ - k' γ| ≤ 1 := fun γ hγ => by
      have a := hk.1 γ hγ
      have b := hk'.1 γ hγ
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    refine Z.supNorm_le _ _ (fun γ hγ => ?_)
    exact Z.cprod_lip hh1 hh2 hk1 hk2
      (fun g hg => Z.le_supNorm (fun γ => h γ - h' γ) 1 b1 g hg)
      (fun g hg => Z.le_supNorm (fun γ => k γ - k' γ) 1 b2 g hg) γ hγ
  · intro h k R S hh hk hvh hvk
    have hh' := Z.adm_of_isAdm hh hvh
    have hk' := Z.adm_of_isAdm hk hvk
    exact fun γ hγ => (Z.cprod_adm hh' hk').van γ hγ
  · intro h hh Y hY γ hγ
    obtain ⟨R0, _, hh'⟩ := Z.isAdm_get hh
    exact cprod_eq h R0 hh' Y hY γ hγ

end E32
end CatalyticLorenzRE

theorem solution :
    (∀ X Y : CatalyticLorenzRE.CPair, X.IsFin → Y.IsFin → ∀ γ : ℝ, 0 ≤ γ →
      CatalyticLorenzRE.cprod X.curve Y.curve γ = (X.toPair.tensor Y.toPair).hockey γ) ∧
    (∀ h k : ℝ → ℝ, CatalyticLorenzRE.IsAdmissible h → CatalyticLorenzRE.IsAdmissible k → ∀ (R S : ℝ) (X Y : ℕ → CatalyticLorenzRE.CPair),
      CatalyticLorenzRE.ApproxSeq h R X → CatalyticLorenzRE.ApproxSeq k S Y →
        CatalyticLorenzRE.UnifConv (fun n => CatalyticLorenzRE.cprodCl (X n).curve (Y n)) (CatalyticLorenzRE.cprod h k)) ∧
    (∀ h k : ℝ → ℝ, CatalyticLorenzRE.IsAdmissible h → CatalyticLorenzRE.IsAdmissible k → CatalyticLorenzRE.IsAdmissible (CatalyticLorenzRE.cprod h k)) ∧
    (∀ h k : ℝ → ℝ, CatalyticLorenzRE.IsAdmissible h → CatalyticLorenzRE.IsAdmissible k →
      ∀ γ : ℝ, 0 ≤ γ → CatalyticLorenzRE.cprod h k γ = CatalyticLorenzRE.cprod k h γ) ∧
    (∀ h k l : ℝ → ℝ, CatalyticLorenzRE.IsAdmissible h → CatalyticLorenzRE.IsAdmissible k → CatalyticLorenzRE.IsAdmissible l →
      ∀ γ : ℝ, 0 ≤ γ → CatalyticLorenzRE.cprod (CatalyticLorenzRE.cprod h k) l γ = CatalyticLorenzRE.cprod h (CatalyticLorenzRE.cprod k l) γ) ∧
    (∀ h h' k : ℝ → ℝ, CatalyticLorenzRE.IsAdmissible h → CatalyticLorenzRE.IsAdmissible h' → CatalyticLorenzRE.IsAdmissible k →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ γ : ℝ, 0 ≤ γ →
        CatalyticLorenzRE.cprod (fun x => (1 - t) * h x + t * h' x) k γ =
            (1 - t) * CatalyticLorenzRE.cprod h k γ + t * CatalyticLorenzRE.cprod h' k γ ∧
          CatalyticLorenzRE.cprod k (fun x => (1 - t) * h x + t * h' x) γ =
            (1 - t) * CatalyticLorenzRE.cprod k h γ + t * CatalyticLorenzRE.cprod k h' γ) ∧
    (∀ h h' k : ℝ → ℝ, CatalyticLorenzRE.IsAdmissible h → CatalyticLorenzRE.IsAdmissible h' → CatalyticLorenzRE.IsAdmissible k →
      (∀ γ : ℝ, 0 ≤ γ → h' γ ≤ h γ) →
        ∀ γ : ℝ, 0 ≤ γ → CatalyticLorenzRE.cprod h' k γ ≤ CatalyticLorenzRE.cprod h k γ ∧ CatalyticLorenzRE.cprod k h' γ ≤ CatalyticLorenzRE.cprod k h γ) ∧
    (∀ h h' k k' : ℝ → ℝ, CatalyticLorenzRE.IsAdmissible h → CatalyticLorenzRE.IsAdmissible h' → CatalyticLorenzRE.IsAdmissible k →
      CatalyticLorenzRE.IsAdmissible k' →
        CatalyticLorenzRE.supNorm (fun γ => CatalyticLorenzRE.cprod h k γ - CatalyticLorenzRE.cprod h' k' γ) ≤
          CatalyticLorenzRE.supNorm (fun γ => h γ - h' γ) + CatalyticLorenzRE.supNorm (fun γ => k γ - k' γ)) ∧
    (∀ (h k : ℝ → ℝ) (R S : ℝ), CatalyticLorenzRE.IsAdmissible h → CatalyticLorenzRE.IsAdmissible k → CatalyticLorenzRE.VanishesFrom h R →
      CatalyticLorenzRE.VanishesFrom k S → CatalyticLorenzRE.VanishesFrom (CatalyticLorenzRE.cprod h k) (R * S)) ∧
    (∀ h : ℝ → ℝ, CatalyticLorenzRE.IsAdmissible h → ∀ Y : CatalyticLorenzRE.CPair, Y.IsFin →
      ∀ γ : ℝ, 0 ≤ γ → CatalyticLorenzRE.cprod h Y.curve γ = CatalyticLorenzRE.cprodCl h Y γ) :=
  CatalyticLorenzRE.E32.props_all
