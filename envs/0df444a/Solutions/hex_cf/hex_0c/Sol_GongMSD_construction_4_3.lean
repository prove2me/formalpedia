-- Prove2me | solution 1 for GongMSD.construction_4_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:13:14.470809+00:00
-- url     : https://prove2.me/submissions/1c3cac24-9881-4a0e-a19b-ca3445207ec7

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace A19C43

abbrev F8 := BinField 3

theorem two_eq_zero : (2 : F8) = 0 := by
  have h11 : (1 : F8) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [← h11]; norm_num

theorem card_F8 : Fintype.card F8 = 8 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 3 (by norm_num)]; norm_num

/-! ### A computable model of `F_8`: bit `k` is the coefficient of `α^k` -/

def madd (a b : Fin 8) : Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 2, 1, 0, 7, 6, 5, 4],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 7, 4, 5, 2, 3, 0, 1],
    ![7, 6, 5, 4, 3, 2, 1, 0]] a b

def mmul (a b : Fin 8) : Fin 8 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 2, 3, 4, 5, 6, 7],
    ![0, 2, 4, 6, 3, 1, 7, 5],
    ![0, 3, 6, 5, 7, 4, 1, 2],
    ![0, 4, 3, 7, 6, 2, 5, 1],
    ![0, 5, 1, 4, 2, 7, 3, 6],
    ![0, 6, 7, 1, 5, 3, 2, 4],
    ![0, 7, 5, 2, 1, 6, 4, 3]] a b

def emb (α : F8) : Fin 8 → F8 :=
  ![0, 1, α, α + 1, α ^ 2, α ^ 2 + 1, α ^ 2 + α, α ^ 2 + α + 1]

/-- the trace in the model: the constant coefficient -/
def trm (a : Fin 8) : ZMod 2 := ![0, 1, 0, 1, 0, 1, 0, 1] a

theorem emb_add (α : F8) (a b : Fin 8) : emb α (madd a b) = emb α a + emb α b := by
  have h2 := two_eq_zero
  fin_cases a <;> fin_cases b <;> simp [madd, emb] <;> grind

section
variable (α : F8) (hα : α ^ 3 = α + 1)
include hα

theorem emb_mul (a b : Fin 8) : emb α (mmul a b) = emb α a * emb α b := by
  have h2 := two_eq_zero
  fin_cases a <;> fin_cases b <;> simp [mmul, emb] <;> grind

theorem emb_inj : Function.Injective (emb α) := by
  have h2 := two_eq_zero
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [emb] at h ⊢ <;> grind

end

theorem trace_formula (x : F8) :
    algebraMap (ZMod 2) F8 (tr x) = x + x ^ 2 + x ^ 4 := by
  unfold tr
  rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank 2 (by norm_num : (3:ℕ) ≠ 0)]
  simp [Finset.sum_range_succ]

theorem tr_emb (α : F8) (hα : α ^ 3 = α + 1) (a : Fin 8) : tr (emb α a) = trm a := by
  have h2 := two_eq_zero
  apply (algebraMap (ZMod 2) F8).injective
  rw [trace_formula]
  fin_cases a <;> simp [emb, trm] <;> grind


/-! ### The matrix (45) in the model -/

def rsm : Fin 8 → Fin 8 := ![0, 2, 4, 3, 6, 7, 5, 1]

def rowm (a : Fin 3) (c : Fin 8) : Fin 8 := ![mmul (rsm c) (rsm c), rsm c, 1] a

def b46m : Fin 3 → Fin 8 := ![7, 3, 5]

def mp2 (x : Fin 8) : Fin 8 := mmul x x
def mp4 (x : Fin 8) : Fin 8 := mp2 (mp2 x)

def msum8 (f : Fin 8 → Fin 8) : Fin 8 := (List.finRange 8).foldr (fun i acc => madd (f i) acc) 0

section
variable (α : F8) (hα : α ^ 3 = α + 1)
include hα

theorem rs_eq (c : Fin 8) : rsPoints8 α c = emb α (rsm c) := by
  have h2 := two_eq_zero
  fin_cases c <;> simp [rsPoints8, rsm, emb] <;> grind

theorem row_eq (a : Fin 3) (c : Fin 8) : mat43 α a c = emb α (rowm a c) := by
  fin_cases a
  · show rsPoints8 α c ^ 2 = emb α (mmul (rsm c) (rsm c))
    rw [emb_mul α hα, rs_eq α hα]; ring
  · exact rs_eq α hα c
  · rfl

omit hα in
theorem b46_eq (i : Fin 3) : basis46 α i = emb α (b46m i) := by
  fin_cases i <;> rfl

end

theorem emb_foldr (α : F8) (f : Fin 8 → Fin 8) (l : List (Fin 8)) :
    emb α (l.foldr (fun i acc => madd (f i) acc) 0) = (l.map fun i => emb α (f i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [List.foldr_cons, emb_add, ih]

theorem emb_msum8 (α : F8) (f : Fin 8 → Fin 8) : emb α (msum8 f) = ∑ i, emb α (f i) := by
  rw [msum8, emb_foldr, Fin.sum_univ_def]

theorem eq41_model : ∀ a b c : Fin 3,
    msum8 (fun i => mmul (mmul (mp4 (rowm a i)) (mp2 (rowm b i))) (rowm c i)) =
      if a = b ∧ b = c ∧ a.val < 2 then 1 else 0 := by
  decide

theorem eq41 (α : F8) (hα : α ^ 3 = α + 1) : Eq41 (mat43 α) 2 := by
  intro a b c
  have e : ∀ i, (1 : F8) * mat43 α a i ^ 4 * mat43 α b i ^ 2 * mat43 α c i =
      emb α (mmul (mmul (mp4 (rowm a i)) (mp2 (rowm b i))) (rowm c i)) := by
    intro i
    rw [row_eq α hα, row_eq α hα, row_eq α hα]
    simp only [mp4, mp2, emb_mul α hα]; ring
  simp only [e]
  rw [← emb_msum8, eq41_model]
  split_ifs <;> rfl

theorem bin_model : ∀ (a : Fin 3) (i : Fin 3) (c : Fin 8) (j : Fin 3),
    mat48bin ⟨3 * a.val + i.val, by omega⟩ ⟨3 * c.val + j.val, by omega⟩ =
      trm (mmul (mmul (rowm a c) (b46m i)) (b46m j)) := by
  decide

theorem bin_eq (α : F8) (hα : α ^ 3 = α + 1) : ∀ (a : Fin 3) (i : Fin 3) (c : Fin 8) (j : Fin 3),
    mat48bin ⟨3 * a.val + i.val, by omega⟩ ⟨3 * c.val + j.val, by omega⟩ =
      tr (mat43 α a c * basis46 α i * basis46 α j) := by
  intro a i c j
  rw [bin_model, row_eq α hα, b46_eq, b46_eq, ← emb_mul α hα, ← emb_mul α hα, tr_emb α hα]


/-! ### Full rank and Z-distance -/

theorem alpha_facts (α : F8) (hα : α ^ 3 = α + 1) : α ≠ 0 ∧ α ≠ 1 ∧ α ^ 2 + α ≠ 0 := by
  have h2 := two_eq_zero
  refine ⟨?_, ?_, ?_⟩
  · intro h; rw [h] at hα; simp at hα
  · intro h; rw [h] at hα; norm_num at hα; exact one_ne_zero (hα.trans h2)
  · intro h; grind

theorem xgen (α : F8) (hα : α ^ 3 = α + 1) : IsXGenerator (mat43 α) 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e0 := congrFun hg 0
  have e7 := congrFun hg 7
  have e1 := congrFun hg 1
  simp [Fin.sum_univ_three, mat43, rsPoints8] at e0 e7 e1
  obtain ⟨h0, h1, h2⟩ := alpha_facts α hα
  have h22 := two_eq_zero
  intro i
  fin_cases i <;> simp <;> grind

theorem orth_span {F : Type*} [Field F] {ι : Type*} [Fintype ι] (v : ι → F) (S : Set (ι → F)) :
    IsOrthTo v (Submodule.span F S) ↔ ∀ w ∈ S, v ⬝ᵥ w = 0 := by
  constructor
  · intro h w hw; exact h w (Submodule.subset_span hw)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]

theorem zdist_eq {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι]
    (L S : Submodule F (ι → F)) (d : ℕ)
    (hlow : ∀ v : ι → F, IsOrthTo v S → ¬ IsOrthTo v L → d ≤ hammingNorm v)
    (v : ι → F) (h1 : IsOrthTo v S) (h2 : ¬ IsOrthTo v L) (h3 : hammingNorm v ≤ d) :
    zDistanceOf L S = d := by
  apply le_antisymm
  · exact iInf_le_of_le v (iInf_le_of_le h1 (iInf_le_of_le h2 (by exact_mod_cast h3)))
  · exact le_iInf fun w => le_iInf fun a => le_iInf fun b => by exact_mod_cast hlow w a b

theorem zdist (α : F8) (hα : α ^ 3 = α + 1) : zDistance (mat43 α) 2 = 2 := by
  unfold zDistance
  have hstab : ∀ v : Fin 8 → F8,
      IsOrthTo v (stabSpace (mat43 α) 2) ↔ ∑ x, v x = 0 := by
    intro v
    unfold stabSpace
    rw [orth_span]
    constructor
    · intro h
      have := h (mat43 α 2) ⟨2, by simp, rfl⟩
      simpa [mat43, dotProduct] using this
    · rintro h _ ⟨a, ha, rfl⟩
      fin_cases a
      · simp at ha
      · simp at ha
      · simpa [mat43, dotProduct] using h
  apply zdist_eq _ _ 2
  · intro v h1 h2'
    rw [hstab] at h1
    by_contra hlt
    apply h2'
    have hv : v = 0 := by
      by_contra hv
      obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
        by_contra hh; push Not at hh; exact hv (funext hh)
      have hothers : ∀ y, y ≠ x → v y = 0 := by
        intro y hy
        by_contra hvy
        apply hlt
        unfold hammingNorm
        have : 1 < (Finset.univ.filter fun i => v i ≠ 0).card := by
          rw [Finset.one_lt_card]
          exact ⟨y, by simp [hvy], x, by simp [hx], hy⟩
        exact this
      rw [Finset.sum_eq_single x (fun y _ hy => hothers y hy) (by simp)] at h1
      exact hx h1
    rw [hv]
    intro w _; simp
  · show IsOrthTo (![1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → F8) _
    rw [hstab]
    simp [Fin.sum_univ_eight, CharTwo.add_self_eq_zero]
  · intro h
    have := h (mat43 α 1) (Submodule.subset_span ⟨1, rfl⟩)
    simp [mat43, dotProduct, rsPoints8, Fin.sum_univ_eight] at this
    exact (alpha_facts α hα).1 this
  · unfold hammingNorm
    have hsub : (Finset.univ.filter fun i => (![1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → F8) i ≠ 0)
        ⊆ {0, 1} := by
      intro x hx
      fin_cases x <;> simp at hx ⊢
    exact (Finset.card_le_card hsub).trans Finset.card_le_two


/-! ### The transversal `CCZ` exponent -/

def bm (b : ZMod 2) : Fin 8 := if b = 0 then 0 else 1

theorem zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  revert b; decide

theorem alg_eq (α : F8) (b : ZMod 2) : algebraMap (ZMod 2) F8 b = emb α (bm b) := by
  rcases zmod2_cases b with rfl | rfl
  · simp [bm, emb]
  · simp [bm, emb]

def zm (w : Fin 3 × Fin 3 → ZMod 2) (a : Fin 3) : Fin 8 :=
  madd (madd (mmul (bm (w (a, 0))) 7) (mmul (bm (w (a, 1))) 3)) (mmul (bm (w (a, 2))) 5)

def cwm (w : Fin 3 × Fin 3 → ZMod 2) (c : Fin 8) : Fin 8 :=
  madd (madd (mmul (zm w 0) (rowm 0 c)) (mmul (zm w 1) (rowm 1 c))) (mmul (zm w 2) (rowm 2 c))

def Pm (w : Fin 3 × Fin 3 → ZMod 2) : ZMod 4 :=
  ∑ c : Fin 8, 2 * liftBit 4 (trm (mmul (cwm w c) 7) * trm (mmul (cwm w c) 3) * trm (mmul (cwm w c) 5))

theorem binExp_eq (α : F8) (hα : α ^ 3 = α + 1) (w : Fin 3 × Fin 3 → ZMod 2) :
    binExponent 4 (basis46 α) (fun b => 2 * liftBit 4 (b 0 * b 1 * b 2)) (mat43 α) w = Pm w := by
  unfold binExponent Pm
  refine Finset.sum_congr rfl fun c _ => ?_
  have hz : ∀ a, bitsVal (basis46 α) (fun j => w (a, j)) = emb α (zm w a) := by
    intro a
    simp only [bitsVal, Fin.sum_univ_three, alg_eq α, b46_eq]
    simp only [← emb_mul α hα, ← emb_add α]
    rfl
  have hcw : codeword (mat43 α) (fun a => bitsVal (basis46 α) fun j => w (a, j)) c =
      emb α (cwm w c) := by
    simp only [codeword, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, hz,
      row_eq α hα]
    simp only [← emb_mul α hα, ← emb_add α]
    rfl
  rw [hcw]
  simp only [sdCoords, b46_eq]
  simp only [← emb_mul α hα, tr_emb α hα]
  rfl

def acoef (j : Fin 3 × Fin 3) : ZMod 4 := if j.1.val < 2 then 2 else 0

def bcoef (j l : Fin 3 × Fin 3) : ZMod 4 := if j.1 = l.1 ∧ j.1.val < 2 ∧ j.2 < l.2 then 1 else 0

set_option maxRecDepth 100000 in
theorem ucl_model : ∀ w : Fin 3 × Fin 3 → ZMod 2,
    Pm w - (2 * liftBit 4 (w (0, 0) * w (0, 1) * w (0, 2)) +
        2 * liftBit 4 (w (1, 0) * w (1, 1) * w (1, 2))) =
      0 + ((4 / 4 : ℕ) : ZMod 4) * ∑ j, acoef j * liftBit 4 (w j) +
        ((4 / 2 : ℕ) : ZMod 4) * ∑ j, ∑ l, bcoef j l * liftBit 4 (w j) * liftBit 4 (w l) := by
  decide +kernel

end A19C43

open A19C43 in
theorem solution (α : BinField 3) (hα : α ^ 3 = α + 1) :
    IsXGenerator (mat43 α) 2 ∧ Eq41 (mat43 α) 2 ∧ zDistance (mat43 α) 2 = 2 ∧
      (∀ (a : Fin 3) (i : Fin 3) (c : Fin 8) (j : Fin 3),
        mat48bin ⟨3 * a.val + i.val, by omega⟩ ⟨3 * c.val + j.val, by omega⟩ =
          tr (mat43 α a c * basis46 α i * basis46 α j)) ∧
      ImplementsUpToClifford 4
        (binExponent 4 (basis46 α) (fun b => 2 * liftBit 4 (b 0 * b 1 * b 2)) (mat43 α))
        (fun w => 2 * liftBit 4 (w (0, 0) * w (0, 1) * w (0, 2)) +
          2 * liftBit 4 (w (1, 0) * w (1, 1) * w (1, 2))) := by
  refine ⟨xgen α hα, eq41 α hα, zdist α hα, bin_eq α hα, ?_⟩
  refine ⟨0, acoef, bcoef, fun w => ?_⟩
  dsimp only
  rw [binExp_eq α hα w]
  exact ucl_model w
