-- Prove2me | solution 1 for IDPDilation.proposition_7_necessity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:02:46.749431+00:00
-- url     : https://prove2.me/submissions/3de529ef-00dd-472c-8321-9f1842f6462f

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

open scoped Pointwise
open FourBlockIP.FPT

/-- The box indicator `0 ≤ y ≤ x` as a separable convex function. -/
noncomputable def p7nBox {n : ℕ} (x : Fin n → ℤ) : SepConvexExt n where
  coord j y := if 0 ≤ y ∧ y ≤ (x j : ℝ) then 0 else ⊤
  no_bot j y := by split_ifs <;> simp
  convex_epi j := by
    have hmem : ∀ q : ℝ × ℝ, ((if 0 ≤ q.1 ∧ q.1 ≤ (x j : ℝ) then (0 : EReal) else ⊤) ≤ (q.2 : EReal))
        ↔ (0 ≤ q.1 ∧ q.1 ≤ (x j : ℝ)) ∧ 0 ≤ q.2 := by
      intro q
      split_ifs with h
      · simp [h, EReal.coe_nonneg]
      · simp [h]
    intro a ha c hc s t hs ht hst
    simp only [Set.mem_ofPred_eq] at ha hc ⊢
    rw [hmem] at ha hc ⊢
    obtain ⟨⟨ha1, ha2⟩, ha3⟩ := ha
    obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨⟨by positivity, ?_⟩, by positivity⟩
    nlinarith

lemma p7nBox_eval_ne_top {n : ℕ} (x y : Fin n → ℤ) (h : (p7nBox x).eval (castVec y) ≠ ⊤) :
    ∀ j, 0 ≤ y j ∧ y j ≤ x j := by
  intro j
  by_contra hj
  apply h
  have hj' : ¬ (0 ≤ (y j : ℝ) ∧ (y j : ℝ) ≤ (x j : ℝ)) := by
    intro hh; exact hj ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (p7nBox x).coord i (castVec y i) := by
    intro i _
    simp only [p7nBox]
    split_ifs <;> simp
  have hle := Finset.single_le_sum hnn (Finset.mem_univ j)
  have htop : (p7nBox x).coord j (castVec y j) = ⊤ := by
    simp only [p7nBox, castVec]; rw [if_neg hj']
  rw [htop] at hle
  exact top_le_iff.mp hle

lemma p7nBox_eval_zero {n : ℕ} (x y : Fin n → ℤ) (h : ∀ j, 0 ≤ y j ∧ y j ≤ x j) :
    (p7nBox x).eval (castVec y) = 0 := by
  unfold SepConvexExt.eval
  apply Finset.sum_eq_zero
  intro j _
  simp only [p7nBox, castVec]
  rw [if_pos ⟨by exact_mod_cast (h j).1, by exact_mod_cast (h j).2⟩]

/-- One step of the induction: peel off a solution of `A x* = M b` below `x`. -/
lemma p7n_step {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (M : ℕ)
    (hconv : ∀ (f : SepConvexExt n) (r : Fin m → ℤ) (Lline : AffineSubspace ℝ (Fin m → ℝ)),
        Module.finrank ℝ Lline.direction = 1 →
        ConvexExtensibleOnExt (valueFn A f r M) {z | castVec z ∈ Lline})
    (b : Fin m → ℤ) (k : ℕ) (hk : 1 ≤ k) (x : Fin n → ℤ) (hx : ∀ j, 0 ≤ x j)
    (hAx : ∀ i, ∑ j, A i j * x j = k * M * b i) :
    ∃ xs : Fin n → ℤ, (∀ j, 0 ≤ xs j ∧ xs j ≤ x j) ∧ ∀ i, ∑ j, A i j * xs j = M * b i := by
  by_cases hb : b = 0
  · exact ⟨0, fun j => ⟨le_refl _, by simpa using hx j⟩, fun i => by simp [hb]⟩
  have hbv : castVec b ≠ 0 := by
    intro h0; apply hb; funext i
    have := congrFun h0 i; simp [castVec] at this; simpa using this
  set f := p7nBox x
  set h := valueFn A f 0 M
  obtain ⟨L, hL⟩ : ∃ L : AffineSubspace ℝ (Fin m → ℝ),
      L = AffineSubspace.mk' 0 (Submodule.span ℝ {castVec b}) := ⟨_, rfl⟩
  have hLdir : Module.finrank ℝ L.direction = 1 := by
    rw [hL, AffineSubspace.direction_mk']
    exact finrank_span_singleton hbv
  have hmemL : ∀ z : Fin m → ℤ, (∃ c : ℤ, z = c • b) → castVec z ∈ L := by
    rintro z ⟨c, rfl⟩
    rw [hL, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero]
    refine Submodule.mem_span_singleton.mpr ⟨(c : ℝ), ?_⟩
    funext i; simp [castVec]
  obtain ⟨F, hFc, hFeq⟩ := hconv f 0 L hLdir
  have h0 : h 0 ≤ 0 := by
    apply sInf_le
    refine ⟨0, ?_, ?_⟩
    · funext i; simp
    · rw [p7nBox_eval_zero x 0 (fun j => ⟨le_refl _, by simpa using hx j⟩)]
  have hkb : h ((k : ℤ) • b) ≤ 0 := by
    apply sInf_le
    refine ⟨x, ?_, ?_⟩
    · funext i
      show ∑ j, A i j * x j = 0 + M • ((k : ℤ) * b i)
      rw [hAx i, nsmul_eq_mul]; ring
    · rw [p7nBox_eval_zero x x (fun j => ⟨hx j, le_refl _⟩)]
  have hF0 : F (castVec (0 : Fin m → ℤ)) ≤ ((0 : ℝ) : EReal) := by
    rw [hFeq 0 (hmemL 0 ⟨0, by simp⟩)]; simpa using h0
  have hFkb : F (castVec ((k : ℤ) • b)) ≤ ((0 : ℝ) : EReal) := by
    rw [hFeq _ (hmemL _ ⟨k, rfl⟩)]; simpa using hkb
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hcomb := hFc (x := (castVec (0 : Fin m → ℤ), (0 : ℝ)))
    (y := (castVec ((k : ℤ) • b), (0 : ℝ))) hF0 hFkb
    (a := 1 - 1 / (k : ℝ)) (b := 1 / (k : ℝ))
    (by rw [sub_nonneg, div_le_one hkpos]; exact_mod_cast hk) (by positivity) (by ring)
  have hpt : (1 - 1 / (k : ℝ)) • (castVec (0 : Fin m → ℤ), (0 : ℝ)) +
      (1 / (k : ℝ)) • (castVec ((k : ℤ) • b), (0 : ℝ)) = (castVec b, 0) := by
    ext i
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, castVec,
        smul_eq_mul, Pi.zero_apply, Int.cast_zero, mul_zero, zero_add, Int.cast_mul,
        Int.cast_natCast]
      field_simp
    · simp
  rw [hpt] at hcomb
  simp only [Set.mem_ofPred_eq] at hcomb
  have hbh : h b ≤ 0 := by
    have e := hFeq b (hmemL b ⟨1, by simp⟩)
    change valueFn A f 0 M b ≤ 0
    rw [← e]; simpa using hcomb
  have hne : ∃ v ∈ {v | ∃ y : Fin n → ℤ,
      (fun i => ∑ j, A i j * y j) = 0 + M • b ∧ v = f.eval (castVec y)}, v ≠ ⊤ := by
    by_contra hc
    push Not at hc
    have : h b = ⊤ := sInf_eq_top.mpr hc
    rw [this] at hbh; exact absurd hbh (by simp)
  obtain ⟨v, ⟨y, hy, rfl⟩, hvt⟩ := hne
  refine ⟨y, p7nBox_eval_ne_top x y hvt, fun i => ?_⟩
  have := congrFun hy i
  simpa [nsmul_eq_mul] using this

lemma p7n_decomp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (M : ℕ)
    (hconv : ∀ (f : SepConvexExt n) (r : Fin m → ℤ) (Lline : AffineSubspace ℝ (Fin m → ℝ)),
        Module.finrank ℝ Lline.direction = 1 →
        ConvexExtensibleOnExt (valueFn A f r M) {z | castVec z ∈ Lline})
    (b : Fin m → ℤ) : ∀ (k : ℕ) (x : Fin n → ℤ), (∀ j, 0 ≤ x j) →
    (∀ i, ∑ j, A i j * x j = ((k + 1 : ℕ) : ℤ) * M * b i) →
    ∃ xs : Fin (k + 1) → Fin n → ℤ, (∀ l j, 0 ≤ xs l j) ∧
      (∀ l i, ∑ j, A i j * xs l j = M * b i) ∧ x = ∑ l, xs l := by
  intro k
  induction k with
  | zero =>
    intro x hx hAx
    refine ⟨fun _ => x, fun _ j => hx j, fun _ i => by simpa using hAx i, by simp⟩
  | succ k ih =>
    intro x hx hAx
    obtain ⟨y, hy, hAy⟩ := p7n_step A M hconv b (k + 2) (by omega) x hx (by
      intro i; rw [hAx i])
    obtain ⟨xs, hxs0, hxsA, hxs⟩ := ih (x - y) (fun j => by simp; exact (hy j).2) (by
      intro i
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hAx i, hAy i]
      push_cast; ring)
    refine ⟨Fin.cons y xs, ?_, ?_, ?_⟩
    · intro l j; refine Fin.cases ?_ (fun l => ?_) l
      · simpa using (hy j).1
      · simpa using hxs0 l j
    · intro l i; refine Fin.cases ?_ (fun l => ?_) l
      · simpa using hAy i
      · simpa using hxsA l i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hxs]; abel

theorem solution (cls : MatrixClass) (M : ℕ) (hM : 0 < M)
    (hconv : ∀ m n (A : Matrix (Fin m) (Fin n) ℤ), (⟨m, n, A⟩ : SizedMatrix) ∈ cls →
      ∀ (f : SepConvexExt n) (r : Fin m → ℤ) (Lline : AffineSubspace ℝ (Fin m → ℝ)),
        Module.finrank ℝ Lline.direction = 1 →
        ConvexExtensibleOnExt (valueFn A f r M) {z | castVec z ∈ Lline}) :
    IDPAfterDilation cls M := by
  intro m n A hA b k x hx
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨yv, hyv, hky⟩ := Set.mem_smul_set.mp hx
  obtain ⟨p, ⟨hp0, hpA⟩, hMp⟩ := Set.mem_smul_set.mp hyv
  have hxj : ∀ j, (x j : ℝ) = k * M * p j := by
    intro j
    have := congrFun hky j
    rw [← hMp] at this
    simp only [Pi.smul_apply, smul_eq_mul, castVec] at this
    rw [← this]; ring
  rcases k with _ | k
  · refine ⟨Fin.elim0, fun l => l.elim0, ?_⟩
    funext j
    have := hxj j
    simp only [Nat.cast_zero, zero_mul] at this
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Pi.zero_apply]
    exact_mod_cast this
  have hx0 : ∀ j, 0 ≤ x j := by
    intro j
    have : (0 : ℝ) ≤ x j := by rw [hxj j]; have := hp0 j; positivity
    exact_mod_cast this
  have hAx : ∀ i, ∑ j, A i j * x j = ((k + 1 : ℕ) : ℤ) * M * b i := by
    intro i
    have hb := congrFun hpA i
    simp only [castVec] at hb
    have : (∑ j, (A i j : ℝ) * (x j : ℝ)) = ((k + 1 : ℕ) : ℝ) * M * (b i : ℝ) := by
      simp_rw [hxj]
      rw [← hb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    exact_mod_cast this
  obtain ⟨xs, hxs0, hxsA, hxs⟩ := p7n_decomp A M (hconv m n A hA) b k x hx0 hAx
  refine ⟨xs, fun l => ?_, hxs⟩
  refine Set.mem_smul_set.mpr ⟨(1 / (M : ℝ)) • castVec (xs l), ⟨fun j => ?_, ?_⟩, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, castVec]
    have := hxs0 l j
    have : (0 : ℝ) ≤ xs l j := by exact_mod_cast this
    positivity
  · funext i
    simp only [Pi.smul_apply, smul_eq_mul, castVec]
    have h1 : (∑ j, (A i j : ℝ) * (xs l j : ℝ)) = M * b i := by exact_mod_cast hxsA l i
    calc (∑ j, (A i j : ℝ) * (1 / (M : ℝ) * (xs l j : ℝ)))
        = (1 / (M : ℝ)) * ∑ j, (A i j : ℝ) * (xs l j : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
      _ = b i := by rw [h1]; field_simp
  · funext j
    simp only [Pi.smul_apply, smul_eq_mul, castVec]
    field_simp
