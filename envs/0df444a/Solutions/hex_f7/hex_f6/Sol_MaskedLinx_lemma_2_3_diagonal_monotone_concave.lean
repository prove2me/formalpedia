-- Prove2me | solution 1 for MaskedLinx.lemma_2_3_diagonal_monotone_concave
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:21:11.979562+00:00
-- url     : https://prove2.me/submissions/0a7ff9ab-c2aa-4ea4-8748-ee85bd8f57ae

import Mathlib
import Definitions.hex_00.hex_72.Def_MaskedLinx_linxObjective
namespace MaskedLinx

/-- **Lemma 2.3 (monotonicity and concavity of the linx objective for diagonal `C`).**
Chen, Fampa, Lee, *Masking Anstreicher's linx bound for improved entropy bounds*,
arXiv:2106.02980v1, Lemma 2.3, p.4:
"Let C := Diag(d), where d ∈ ℝⁿ satisfies d₁ ≥ d₂ ≥ ··· ≥ dₙ > 0 and 0 ≤ x ≤ e. Then f(C,s;x)
strictly increases with xᵢ, if dᵢ > 1, does not change with xᵢ, if dᵢ = 1, and strictly decreases
with xᵢ, if dᵢ < 1. Furthermore, f(C,s;·) is concave in [0,1]ⁿ and strictly concave if dᵢ ≠ 1,
for all i ∈ N."

Here `f(C,s;x)` is the unscaled objective `linxObjective (diagonal d) s 1 x`. The conclusion has
six parts:
1. `f` is finite on the box `[0,1]ⁿ` (the first line of the paper's proof);
2. for `dᵢ > 1`, `t ↦ f(x with xᵢ := t)` is strictly increasing on `[0,1]`;
3. for `dᵢ = 1`, it is constant on `[0,1]`;
4. for `dᵢ < 1`, it is strictly decreasing on `[0,1]`;
5. `f` (as a real-valued function) is concave on `[0,1]ⁿ`;
6. if `dᵢ ≠ 1` for all `i`, it is strictly concave on `[0,1]ⁿ`.

**Formalization Note.** Indices are `Fin n` (0-based) and `d₁ ≥ ⋯ ≥ dₙ` is `Antitone d`.
Concavity is stated for `EReal.toReal ∘ f`, which is faithful because part 1 asserts that `f` is
finite on the box. -/

theorem _root_.solution (n : ℕ) (d : Fin n → ℝ) (hd : Antitone d)
    (hpos : ∀ i, 0 < d i) (s : ℕ) :
    (∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1,
      linxObjective (Matrix.diagonal d) s 1 x ≠ ⊥ ∧
      linxObjective (Matrix.diagonal d) s 1 x ≠ ⊤) ∧
    (∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1, ∀ i, 1 < d i →
      StrictMonoOn (fun t => linxObjective (Matrix.diagonal d) s 1 (Function.update x i t))
        (Set.Icc 0 1)) ∧
    (∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1, ∀ i, d i = 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      linxObjective (Matrix.diagonal d) s 1 (Function.update x i t) =
        linxObjective (Matrix.diagonal d) s 1 x) ∧
    (∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1, ∀ i, d i < 1 →
      StrictAntiOn (fun t => linxObjective (Matrix.diagonal d) s 1 (Function.update x i t))
        (Set.Icc 0 1)) ∧
    ConcaveOn ℝ (Set.Icc (0 : Fin n → ℝ) 1)
      (fun x => (linxObjective (Matrix.diagonal d) s 1 x).toReal) ∧
    ((∀ i, d i ≠ 1) → StrictConcaveOn ℝ (Set.Icc (0 : Fin n → ℝ) 1)
      (fun x => (linxObjective (Matrix.diagonal d) s 1 x).toReal)) := by
  classical
  let box := Set.Icc (0 : Fin n → ℝ) 1
  let q := fun (x : Fin n → ℝ) i => 1 + (d i ^ 2 - 1) * x i
  have pos (x) (hx : x ∈ box) (i) : 0 < q x i := by
    have lo : 0 ≤ x i := hx.1 i
    have hi : x i ≤ 1 := hx.2 i
    by_cases h : x i = 0
    · simp [q,h]
    · have hp := mul_pos (sq_pos_of_pos (hpos i)) (lt_of_le_of_ne lo (Ne.symm h)); dsimp [q]; linarith
  have mat (x) : linxMatrix (Matrix.diagonal d) 1 x = Matrix.diagonal (q x) := by
    simp only [linxMatrix,one_smul,Matrix.diagonal_mul_diagonal,Matrix.diagonal_add]; congr 1; funext i; dsimp [q]; ring
  have form (x) (hx : x ∈ box) : linxObjective (Matrix.diagonal d) s 1 x = (((1/2:ℝ)*∑ i, Real.log (q x i):ℝ):EReal) := by
    have pd := Matrix.PosDef.diagonal (pos x hx)
    simp [linxObjective,mat,pd,Matrix.det_diagonal,Real.log_prod (fun i _ => (pos x hx i).ne')]
  have inBox (x) (hx : x ∈ box) (i) (t : ℝ) (ht : t ∈ Set.Icc 0 1) : Function.update x i t ∈ box := by
    constructor <;> intro j
    · change 0 ≤ Function.update x i t j
      by_cases h : j=i
      · subst j; rw [Function.update_self]; exact ht.1
      · rw [Function.update_of_ne h]; exact hx.1 j
    · change Function.update x i t j ≤ 1
      by_cases h : j=i
      · subst j; rw [Function.update_self]; exact ht.2
      · rw [Function.update_of_ne h]; exact hx.2 j
  have diff (x) (hx : x ∈ box) (i) (t u : ℝ) (ht : t ∈ Set.Icc 0 1) (hu : u ∈ Set.Icc 0 1)
      (hlt : (d i^2-1)*t < (d i^2-1)*u) : linxObjective (Matrix.diagonal d) s 1 (Function.update x i t) < linxObjective (Matrix.diagonal d) s 1 (Function.update x i u) := by
    rw [form _ (inBox x hx i t ht), form _ (inBox x hx i u hu), EReal.coe_lt_coe_iff]; apply mul_lt_mul_of_pos_left _ (by norm_num)
    apply Finset.sum_lt_sum
    · intro j _; by_cases h : j=i
      · subst j; apply Real.log_le_log (pos _ (inBox x hx i t ht) i); simpa [q] using hlt.le
      · simp [q,Function.update_of_ne h]
    · refine ⟨i,Finset.mem_univ _,Real.log_lt_log (pos _ (inBox x hx i t ht) i) ?_⟩; simpa [q] using hlt
  have cv : Convex ℝ box := convex_Icc _ _
  have aff (x y : Fin n → ℝ) (a b : ℝ) (hab : a+b=1) (i) : q (a • x + b • y) i = a * q x i + b * q y i := by
    dsimp [q]; linear_combination -hab
  have mix (x y) (hx : x ∈ box) (hy : y ∈ box) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) (i) : a * Real.log (q x i) + b * Real.log (q y i) ≤ Real.log (q (a • x+b • y) i) := by
    rw [aff _ _ _ _ hab]; exact strictConcaveOn_log_Ioi.concaveOn.2 (pos x hx i) (pos y hy i) ha hb hab
  refine ⟨?_,?_,?_,?_,⟨cv,?_⟩,?_⟩
  · intro x hx; rw [form x hx]; exact ⟨EReal.coe_ne_bot _,EReal.coe_ne_top _⟩
  · intro x hx i hi t ht u hu htu; apply diff x hx i t u ht hu; exact mul_lt_mul_of_pos_left htu (by nlinarith [sq_nonneg (d i-1)])
  · intro x hx i hi t ht; rw [form _ (inBox x hx i t ht),form x hx]; congr 2; apply Finset.sum_congr rfl; intro j _; by_cases h : j=i <;> simp [q,h,hi,Function.update_of_ne, *]
  · intro x hx i hi t ht u hu htu; apply diff x hx i u t hu ht; exact mul_lt_mul_of_neg_left htu (by nlinarith [mul_pos (sub_pos.mpr hi) (add_pos (hpos i) zero_lt_one)])
  · intro x hx y hy a b ha hb hab
    dsimp only
    rw [form x hx,form y hy,form _ (cv hx hy ha hb hab)]; simp only [EReal.toReal_coe,smul_eq_mul]
    have z := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mix x y hx hy a b ha hb hab i); rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at z; linarith
  · intro hn; refine ⟨cv,?_⟩; intro x hx y hy hxy a b ha hb hab
    dsimp only
    rw [form x hx,form y hy,form _ (cv hx hy ha.le hb.le hab)]; simp only [EReal.toReal_coe,smul_eq_mul]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
    have neq : q x i ≠ q y i := by
      intro e; simp only [q,add_right_inj] at e; exact hi (mul_left_cancel₀ (by intro he; apply hn i; nlinarith [hpos i] : d i^2-1≠0) e)
    have hstrict := strictConcaveOn_log_Ioi.2 (pos x hx i) (pos y hy i) neq ha hb hab
    have z := Finset.sum_lt_sum (s:=Finset.univ) (fun j _ => mix x y hx hy a b ha.le hb.le hab j) ⟨i,Finset.mem_univ _,by rw [aff _ _ _ _ hab]; exact hstrict⟩
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at z; linarith

end MaskedLinx
