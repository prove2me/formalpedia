-- Prove2me | solution 1 for NCFactorClosure607.Circuits.Aux.subst_removal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:57:16.617577+00:00
-- url     : https://prove2.me/submissions/72698f60-5386-4237-9577-8e121dd440dc

import Mathlib
import Definitions.hex_4f.hex_a9.Def_NCFactorClosure607_Circuits_TransitionMatrices

open NCFactorClosure607.Circuits

namespace NCFactorClosure607.Circuits.REM

variable {F : Type*} [Field F] {X : Type*}

theorem symm_single (w : FreeMonoid X) (a : F) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.single w a) =
      a • (wordPoly w : FreeAlgebra F X) := by
  show (MonoidAlgebra.lift F (FreeAlgebra F X) (FreeMonoid X)) (FreeMonoid.lift (FreeAlgebra.ι F))
    (MonoidAlgebra.single w a) = _
  rw [MonoidAlgebra.lift_single, FreeMonoid.lift_apply]
  rfl

theorem expand (P : FreeAlgebra F X) :
    P = (coeffs P).sum (fun w a => a • wordPoly w) := by
  conv_lhs => rw [← FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm_apply_apply P,
    ← MonoidAlgebra.sum_coeff_single (FreeAlgebra.equivMonoidAlgebraFreeMonoid P)]
  rw [map_finsuppSum]
  simp only [symm_single]
  rfl

theorem wordPoly_append (u w : List X) :
    (wordPoly (FreeMonoid.ofList (u ++ w)) : FreeAlgebra F X) =
      wordPoly (FreeMonoid.ofList u) * wordPoly (FreeMonoid.ofList w) := by
  simp [wordPoly, List.map_append, List.prod_append]

theorem lift_wordPoly {A : Type*} [Semiring A] [Algebra F A] (f : X → A) (w : FreeMonoid X) :
    FreeAlgebra.lift F f (wordPoly w) = (w.toList.map f).prod := by
  unfold wordPoly
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp


section block
variable (data : CofactorData F X)

theorem block (P : FreeAlgebra F X) :
    data.substMatrix P none none = P ∧ (∀ i, data.substMatrix P (some i) none = 0) ∧
      ∀ i j, data.substMatrix P (some i) (some j) =
        algebraMap F (FreeAlgebra F X) (FreeAlgebra.lift F data.eraseMatrix P i j) := by
  induction P using FreeAlgebra.induction with
  | grade0 r =>
    simp only [CofactorData.substMatrix, AlgHom.commutes, Matrix.algebraMap_matrix_apply]
    refine ⟨by simp, fun i => by simp, fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | grade1 x =>
    simp only [CofactorData.substMatrix, FreeAlgebra.lift_ι_apply]
    refine ⟨rfl, fun i => rfl, fun i j => rfl⟩
  | mul a b ha hb =>
    simp only [CofactorData.substMatrix, map_mul] at *
    obtain ⟨ha1, ha2, ha3⟩ := ha
    obtain ⟨hb1, hb2, hb3⟩ := hb
    refine ⟨?_, fun i => ?_, fun i j => ?_⟩
    · rw [Matrix.mul_apply, Fintype.sum_option]
      simp [ha1, hb1, hb2]
    · rw [Matrix.mul_apply, Fintype.sum_option]
      simp [ha2, hb2]
    · rw [Matrix.mul_apply, Fintype.sum_option, Matrix.mul_apply]
      simp [ha2, ha3, hb3, map_sum]
  | add a b ha hb =>
    simp only [CofactorData.substMatrix, map_add, Matrix.add_apply] at *
    obtain ⟨ha1, ha2, ha3⟩ := ha
    obtain ⟨hb1, hb2, hb3⟩ := hb
    refine ⟨by rw [ha1, hb1], fun i => by rw [ha2, hb2, add_zero], fun i j => by rw [ha3, hb3]⟩

end block

section words
variable (data : CofactorData F X)

noncomputable def E (l : List X) : Matrix (Fin (data.b + 1)) (Fin (data.b + 1)) F :=
  (l.map data.eraseMatrix).prod

theorem wordPoly_cons (x : X) (m : List X) :
    (wordPoly (FreeMonoid.ofList (x :: m)) : FreeAlgebra F X) =
      FreeAlgebra.ι F x * wordPoly (FreeMonoid.ofList m) := by
  simp [wordPoly]

theorem wordPoly_nil : (wordPoly (FreeMonoid.ofList ([] : List X)) : FreeAlgebra F X) = 1 := by
  simp [wordPoly]

theorem Mw_some_some (l : List X) (i j : Fin (data.b + 1)) :
    (l.map data.transMatrix).prod (some i) (some j) =
      algebraMap F (FreeAlgebra F X) (E data l i j) := by
  have h := (block data (wordPoly (FreeMonoid.ofList l))).2.2 i j
  simp only [CofactorData.substMatrix, lift_wordPoly] at h
  exact h

theorem Mw_none_some (l : List X) (j : Fin (data.b + 1)) :
    (l.map data.transMatrix).prod none (some j) =
      ∑ k ∈ Finset.range l.length, wordPoly (FreeMonoid.ofList (l.take k)) *
        algebraMap F (FreeAlgebra F X) (E data (l.drop k) 0 j) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Fintype.sum_option]
    simp only [Mw_some_some, ih]
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.take_succ_cons, List.drop_succ_cons, List.take_zero, List.drop_zero,
      wordPoly_cons, wordPoly_nil, one_mul]
    congr 1
    · simp only [CofactorData.transMatrix, Matrix.of_apply, Finset.mul_sum, mul_assoc]
    · simp only [CofactorData.transMatrix, Matrix.of_apply, ← map_mul, ← map_sum, E,
        List.map_cons, List.prod_cons, Matrix.mul_apply]

end words

section scalar
open scoped Classical
variable (data : CofactorData F X)

theorem A_succ (x : X) (k : Fin (data.b + 1)) (t : Fin data.b) :
    data.eraseMatrix x k t.succ = if k = t.castSucc ∧ data.letter t = x then 1 else 0 := by
  simp only [CofactorData.eraseMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single t]
  · have : ¬ ((0 : Fin (data.b + 1)) = t.succ) := (Fin.succ_ne_zero t).symm
    simp only [this, false_and, and_false, if_false, add_zero, true_and]
    by_cases h1 : k = t.castSucc
    · subst h1; simp
    · simp [h1, Ne.symm h1]
  · intro t' _ ht'
    have : ¬ (t'.succ = t.succ) := fun h => ht' (Fin.succ_injective _ h)
    have h0 : ¬ ((0 : Fin (data.b + 1)) = t.succ) := (Fin.succ_ne_zero t).symm
    simp [this, h0]
  · simp

theorem A_zero (x : X) (k : Fin (data.b + 1)) :
    data.eraseMatrix x k 0 =
      ∑ t : Fin data.b, if t.castSucc = k ∧ data.letter t = x then data.resetCoeff t else 0 := by
  simp only [CofactorData.eraseMatrix, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro t _
  have : ¬ (t.succ = (0 : Fin (data.b + 1))) := Fin.succ_ne_zero t
  simp [this]

theorem E_nil : E data [] = 1 := by simp [E]

theorem E_append (u w : List X) : E data (u ++ w) = E data u * E data w := by
  simp [E, List.map_append, List.prod_append]

theorem E_concat (z : List X) (x : X) : E data (z ++ [x]) = E data z * data.eraseMatrix x := by
  simp [E, List.map_append, List.prod_append]

theorem E_concat_succ (z : List X) (x : X) (t : Fin data.b) :
    E data (z ++ [x]) 0 t.succ = E data z 0 t.castSucc * (if data.letter t = x then 1 else 0) := by
  rw [E_concat, Matrix.mul_apply]
  simp only [A_succ]
  rw [Finset.sum_eq_single t.castSucc]
  · simp
  · intro k _ hk; simp [hk]
  · simp

theorem E_recursion (z : List X) (hz : z ≠ []) :
    E data z 0 0 = ∑ t : Fin data.b, E data z 0 t.succ * data.resetCoeff t := by
  obtain ⟨z', x, rfl⟩ := List.eq_nil_or_concat z |>.resolve_left hz
  rw [List.concat_eq_append, E_concat, Matrix.mul_apply]
  simp only [A_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← E_concat, E_concat_succ]
  rw [Finset.sum_eq_single t.castSucc]
  · by_cases h : data.letter t = x <;> simp [h]
  · intro k _ hk; simp [Ne.symm hk]
  · simp

end scalar

section suffix
open scoped Classical
variable (data : CofactorData F X)

theorem suffix_concat_iff {α : Type*} (l1 l2 : List α) (a b : α) :
    (l1 ++ [a]) <:+ (l2 ++ [b]) ↔ l1 <:+ l2 ∧ a = b := by
  rw [← List.reverse_prefix]; simp [and_comm]

theorem E_zero_j (z : List X) : ∀ j : Fin (data.b + 1),
    E data z 0 j = if data.word.toList.take j <:+ z then E data (z.take (z.length - j)) 0 0
      else 0 := by
  induction z using List.reverseRecOn with
  | nil =>
    intro j
    cases j using Fin.cases with
    | zero => simp
    | succ t =>
      rw [E_nil, Matrix.one_apply_ne (Fin.succ_ne_zero t).symm]
      have hne : data.word.toList.take (t.succ : ℕ) ≠ [] := by
        intro h
        rw [List.take_eq_nil_iff] at h
        rcases h with h | h
        · simp at h
        · have := t.isLt; simp [CofactorData.b, h] at this
      rw [if_neg (fun h => hne (List.suffix_nil.mp h))]
  | append_singleton z x ih =>
    intro j
    cases j using Fin.cases with
    | zero => simp only [Fin.val_zero, List.take_zero, List.nil_suffix, if_true, Nat.sub_zero]; rw [List.take_of_length_le (by simp)]
    | succ t =>
      rw [E_concat_succ, ih t.castSucc]
      have ht : (t : ℕ) < data.word.toList.length := t.isLt
      have htake : data.word.toList.take ((t.succ : Fin (data.b + 1)) : ℕ) =
          data.word.toList.take (t : ℕ) ++ [data.word.toList[(t : ℕ)]] := by
        rw [Fin.val_succ]; exact List.take_succ_eq_append_getElem ht
      simp only [htake, suffix_concat_iff]
      have hlet : data.letter t = data.word.toList[(t : ℕ)] := rfl
      simp only [Fin.val_castSucc, hlet]
      by_cases h1 : data.word.toList.take (t : ℕ) <:+ z
      · have hlen : (t : ℕ) ≤ z.length := by
          have := h1.length_le; simp at this; omega
        have : (z ++ [x]).take ((z ++ [x]).length - ((t.succ : Fin (data.b + 1)) : ℕ)) =
            z.take (z.length - t) := by
          rw [List.take_append_of_le_length (by simp)]
          congr 1; simp
        rw [this]
        by_cases h2 : data.word.toList[(t : ℕ)] = x
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]

end suffix

section key
open scoped Classical
variable (data : CofactorData F X)

theorem E_last (z : List X) :
    E data z 0 (Fin.last data.b) = if data.word.toList <:+ z then
      E data (z.take (z.length - data.b)) 0 0 else 0 := by
  rw [E_zero_j]
  simp only [Fin.val_last]
  rw [List.take_of_length_le (le_refl _)]

theorem eq_drop_of_E_ne (y s : List X) (hs : s.length ≤ data.b)
    (hE : E data (y ++ s) 0 (Fin.last data.b) ≠ 0) :
    s = data.word.toList.drop (data.b - s.length) := by
  rw [E_last] at hE
  split_ifs at hE with h1
  · have : s <:+ data.word.toList :=
      List.suffix_of_suffix_length_le (List.suffix_append y s) h1 hs
    exact List.suffix_iff_eq_drop.mp this
  · exact absurd rfl hE

theorem supp_len (h : FreeAlgebra F X) (hdata : data.ValidFor h) (s : FreeMonoid X)
    (hs : s ∈ (coeffs h).support) : s.toList.length ≤ data.b := by
  rw [hdata.2.1]
  exact Finset.le_sup (f := fun w : FreeMonoid X => w.toList.length) hs

theorem E_append_drop (y : List X) (t : Fin data.b) :
    E data (y ++ data.word.toList.drop ((t : ℕ) + 1)) 0 (Fin.last data.b) =
      E data y 0 t.succ := by
  rw [E_last, E_zero_j data y t.succ]
  simp only [Fin.val_succ]
  have hiff : data.word.toList <:+ y ++ data.word.toList.drop ((t : ℕ) + 1) ↔
      data.word.toList.take ((t : ℕ) + 1) <:+ y := by
    have := List.suffix_append_self_iff (l₁ := data.word.toList.take ((t : ℕ) + 1)) (l₂ := y)
      (l₃ := data.word.toList.drop ((t : ℕ) + 1))
    rwa [List.take_append_drop] at this
  by_cases h1 : data.word.toList.take ((t : ℕ) + 1) <:+ y
  · rw [if_pos (hiff.mpr h1), if_pos h1]
    have ht : (t : ℕ) < data.b := t.isLt
    have hlen : (t : ℕ) + 1 ≤ y.length := by
      have := h1.length_le; simp at this; omega
    have hb' : data.b = data.word.toList.length := rfl
    have heq : (y ++ data.word.toList.drop ((t : ℕ) + 1)).take
        ((y ++ data.word.toList.drop ((t : ℕ) + 1)).length - data.b) = y.take (y.length - ((t : ℕ) + 1)) := by
      rw [List.take_append_of_le_length (by simp)]
      congr 1
      simp only [List.length_append, List.length_drop]
      omega
    rw [heq]
  · rw [if_neg (fun h => h1 (hiff.mp h)), if_neg h1]

theorem key (h : FreeAlgebra F X) (hdata : data.ValidFor h) (y : List X) (hy : y ≠ []) :
    (coeffs h).sum (fun s a => a * E data (y ++ s.toList) 0 (Fin.last data.b)) = 0 := by
  have hc : data.c ≠ 0 := hdata.2.2.2.1
  let g : ℕ → F := fun ℓ => coeff (FreeMonoid.ofList (data.word.toList.drop ℓ)) h *
    E data (y ++ data.word.toList.drop ℓ) 0 (Fin.last data.b)
  have hsum : (coeffs h).sum (fun s a => a * E data (y ++ s.toList) 0 (Fin.last data.b)) =
      ∑ ℓ ∈ Finset.range (data.b + 1), g ℓ := by
    unfold Finsupp.sum
    apply Finset.sum_bij_ne_zero (fun s _ _ => data.b - s.toList.length)
    · intro s _ _; simp only [Finset.mem_range]; omega
    · intro s1 h1 n1 s2 h2 n2 heq
      have e1 := eq_drop_of_E_ne data y s1.toList (supp_len data h hdata s1 h1)
        (right_ne_zero_of_mul n1)
      have e2 := eq_drop_of_E_ne data y s2.toList (supp_len data h hdata s2 h2)
        (right_ne_zero_of_mul n2)
      have : s1.toList = s2.toList := by rw [e1, e2, heq]
      exact FreeMonoid.toList.injective this
    · intro ℓ hℓ hg
      rw [Finset.mem_range] at hℓ
      refine ⟨FreeMonoid.ofList (data.word.toList.drop ℓ), ?_, ?_, ?_⟩
      · rw [Finsupp.mem_support_iff]; exact left_ne_zero_of_mul hg
      · exact hg
      · have hb' : data.b = data.word.toList.length := rfl
        simp only [FreeMonoid.toList_ofList, List.length_drop]; omega
    · intro s hs n
      have e := eq_drop_of_E_ne data y s.toList (supp_len data h hdata s hs)
        (right_ne_zero_of_mul n)
      simp only [g]
      rw [← e, FreeMonoid.ofList_toList]
      rfl
  rw [hsum, Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range (fun t => g (t + 1))]
  have hg0 : g 0 = data.c * E data y 0 0 := by
    simp only [g, List.drop_zero, FreeMonoid.ofList_toList]
    rw [← hdata.2.2.1, E_last, if_pos (List.suffix_append _ _)]
    congr 3
    rw [List.take_append_of_le_length (by simp)]
    simp
  have hgt : ∀ t : Fin data.b, g ((t : ℕ) + 1) = -(data.resetCoeff t) * data.c * E data y 0 t.succ := by
    intro t
    simp only [g]
    rw [E_append_drop]
    have hlen : (t : ℕ) < data.suffixCoeffs.length := by rw [hdata.2.2.2.2.1]; exact t.isLt
    have hd := hdata.2.2.2.2.2 t hlen
    rw [← hd]
    simp only [CofactorData.resetCoeff, neg_neg, List.getD_eq_getElem _ _ hlen]
    rw [mul_assoc (data.suffixCoeffs[(t : ℕ)]), inv_mul_cancel₀ hc, mul_one]
  simp only [hgt, hg0]
  rw [E_recursion data y hy, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro t _
  ring

end key

section assemble
open scoped Classical
open Matrix
variable (data : CofactorData F X)

theorem lift_eq_sum (Q : FreeAlgebra F X) :
    FreeAlgebra.lift F data.eraseMatrix Q =
      ∑ s ∈ (coeffs Q).support, coeffs Q s • E data s.toList := by
  conv_lhs => rw [expand Q]
  unfold Finsupp.sum
  simp only [map_sum, map_smul, lift_wordPoly, E]

theorem subst_eq_sum (Q : FreeAlgebra F X) :
    data.substMatrix Q =
      ∑ s ∈ (coeffs Q).support, coeffs Q s • (s.toList.map data.transMatrix).prod := by
  unfold CofactorData.substMatrix
  conv_lhs => rw [expand Q]
  unfold Finsupp.sum
  simp only [map_sum, map_smul, lift_wordPoly]

def V (vec : Fin (data.b + 1) → F) : Prop := ∀ y : List X, y ≠ [] → (E data y *ᵥ vec) 0 = 0

theorem V_closed (Q : FreeAlgebra F X) (vec : Fin (data.b + 1) → F) (hv : V data vec) :
    V data (FreeAlgebra.lift F data.eraseMatrix Q *ᵥ vec) := by
  intro y hy
  rw [Matrix.mulVec_mulVec, lift_eq_sum, Finset.mul_sum, Matrix.sum_mulVec, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro s _
  rw [Matrix.mul_smul, Matrix.smul_mulVec, ← E_append, Pi.smul_apply,
    hv _ (by simp [hy]), smul_zero]

theorem R_zero (g : FreeAlgebra F X) : ∀ vec : Fin (data.b + 1) → F, V data vec →
    ∑ i, data.substMatrix g none (some i) * algebraMap F (FreeAlgebra F X) (vec i) = 0 := by
  induction g using FreeAlgebra.induction with
  | grade0 r =>
    intro vec _
    simp [CofactorData.substMatrix, Matrix.algebraMap_matrix_apply]
  | grade1 x =>
    intro vec hv
    have := hv [x] (by simp)
    have e : ∀ i, data.substMatrix (FreeAlgebra.ι F x) none (some i) =
        algebraMap F (FreeAlgebra F X) (data.eraseMatrix x 0 i) := fun i => by
      simp only [CofactorData.substMatrix, FreeAlgebra.lift_ι_apply]; rfl
    simp only [e, ← map_mul, ← map_sum]
    simp only [E, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Matrix.mulVec, dotProduct] at this
    rw [this, map_zero]
  | add a b ha hb =>
    intro vec hv
    simp only [CofactorData.substMatrix, map_add, Matrix.add_apply, add_mul,
      Finset.sum_add_distrib] at *
    rw [ha vec hv, hb vec hv, add_zero]
  | mul a b ha hb =>
    intro vec hv
    have hb' := hb vec hv
    have ha' := ha _ (V_closed data b vec hv)
    have hsplit : ∀ i, data.substMatrix (a * b) none (some i) =
        a * data.substMatrix b none (some i) +
          ∑ k, data.substMatrix a none (some k) *
            algebraMap F (FreeAlgebra F X) (FreeAlgebra.lift F data.eraseMatrix b k i) := by
      intro i
      have h1 := (block data a).1
      have h3 := (block data b).2.2
      simp only [CofactorData.substMatrix] at h1 h3 ⊢
      rw [map_mul, Matrix.mul_apply, Fintype.sum_option, h1]
      simp only [h3]
    simp only [hsplit, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hb',
      mul_zero, zero_add, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [← ha']
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum]

theorem inner_eq (s : List X) (hs : s.length ≤ data.b) (hb : 1 ≤ data.b) :
    ∑ k ∈ Finset.range s.length, (wordPoly (FreeMonoid.ofList (s.take k)) : FreeAlgebra F X) *
        algebraMap F (FreeAlgebra F X) (E data (s.drop k) 0 (Fin.last data.b)) =
      if s = data.word.toList then 1 else 0 := by
  have hb' : data.b = data.word.toList.length := rfl
  have hcond : ∀ k, data.word.toList <:+ s.drop k → k = 0 ∧ s = data.word.toList := by
    intro k hk
    have hl := hk.length_le
    simp only [List.length_drop] at hl
    have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨rfl, ?_⟩
    rw [List.drop_zero] at hk
    exact (hk.eq_of_length (by omega)).symm
  by_cases hsv : s = data.word.toList
  · rw [if_pos hsv]
    rw [Finset.sum_eq_single 0]
    · simp only [List.take_zero, List.drop_zero, wordPoly_nil, one_mul]
      rw [E_last, if_pos (by rw [hsv]), hsv, Nat.sub_self, List.take_zero, E_nil]
      simp
    · intro k _ hk
      rw [E_last, if_neg (fun h => hk (hcond k h).1)]
      simp
    · intro h; exfalso; apply h; rw [Finset.mem_range, hsv]; omega
  · rw [if_neg hsv]
    apply Finset.sum_eq_zero
    intro k _
    rw [E_last, if_neg (fun h => hsv (hcond k h).2)]
    simp

theorem hM_last (h : FreeAlgebra F X) (hb : 1 ≤ data.b) (hdata : data.ValidFor h) :
    data.substMatrix h none (some (Fin.last data.b)) = algebraMap F (FreeAlgebra F X) data.c := by
  rw [subst_eq_sum, Matrix.sum_apply]
  simp only [Matrix.smul_apply]
  have : ∀ s ∈ (coeffs h).support, coeffs h s • (s.toList.map data.transMatrix).prod none
      (some (Fin.last data.b)) = coeffs h s • (if s.toList = data.word.toList then 1 else 0) := by
    intro s hs
    rw [Mw_none_some, inner_eq data s.toList (supp_len data h hdata s hs) hb]
  rw [Finset.sum_congr rfl this, Finset.sum_eq_single data.word]
  · rw [if_pos rfl]
    have hc' : coeffs h data.word = data.c := hdata.2.2.1.symm
    rw [hc', Algebra.smul_def, mul_one]
  · intro s _ hs
    rw [if_neg (fun h' => hs (FreeMonoid.toList.injective h')), smul_zero]
  · intro hnot
    rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]

theorem main (h : FreeAlgebra F X) (hb : 1 ≤ data.b) (hdata : data.ValidFor h)
    (g : FreeAlgebra F X) :
    algebraMap F (FreeAlgebra F X) data.c⁻¹ *
      data.substMatrix (g * h) none (some (Fin.last data.b)) = g := by
  have hc : data.c ≠ 0 := hdata.2.2.2.1
  let vec0 : Fin (data.b + 1) → F := fun i => FreeAlgebra.lift F data.eraseMatrix h i (Fin.last data.b)
  have hV : V data vec0 := by
    intro y hy
    have := key data h hdata y hy
    rw [← this]
    simp only [Matrix.mulVec, dotProduct, vec0]
    rw [← Matrix.mul_apply, lift_eq_sum, Finset.mul_sum, Matrix.sum_apply]
    unfold Finsupp.sum
    apply Finset.sum_congr rfl
    intro s _
    rw [Matrix.mul_smul, ← E_append, Matrix.smul_apply, smul_eq_mul]
  have hR := R_zero data g vec0 hV
  have hsplit : data.substMatrix (g * h) none (some (Fin.last data.b)) =
      g * algebraMap F (FreeAlgebra F X) data.c +
        ∑ i, data.substMatrix g none (some i) * algebraMap F (FreeAlgebra F X) (vec0 i) := by
    have h1 := (block data g).1
    have h3 := (block data h).2.2
    have hl := hM_last data h hb hdata
    simp only [CofactorData.substMatrix] at h1 h3 hl ⊢
    rw [map_mul, Matrix.mul_apply, Fintype.sum_option, h1, hl]
    simp only [h3, vec0]
  rw [hsplit, hR, add_zero, ← Algebra.commutes, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ hc, map_one, one_mul]

end assemble
end NCFactorClosure607.Circuits.REM

theorem solution {F : Type*} [Field F] {X : Type*} (h : FreeAlgebra F X)
    (data : CofactorData F X) (hb : 1 ≤ data.b) (hdata : data.ValidFor h)
    (g : FreeAlgebra F X) :
    algebraMap F (FreeAlgebra F X) data.c⁻¹ *
      data.substMatrix (g * h) none (some (Fin.last data.b)) = g :=
  NCFactorClosure607.Circuits.REM.main data h hb hdata g
