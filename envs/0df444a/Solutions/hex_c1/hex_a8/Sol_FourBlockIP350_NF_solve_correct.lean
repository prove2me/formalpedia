-- Prove2me | solution 1 for FourBlockIP350.NF.solve_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:21:22.376053+00:00
-- url     : https://prove2.me/submissions/15acdd6d-7e51-4617-b713-93960107c63e

import Mathlib
import Definitions.hex_91.hex_5f.Def_FourBlockIP350_NF_Spec
import Theorems.hex_df.hex_c4.Thm_FourBlockIP350_NF_loop_correct
namespace FourBlockIP350.NF.AUX
open FourBlockIP350.Main FourBlockIP350.NF
open scoped BigOperators
theorem length_flatMap_unif {α β : Type} (l : List α) (f : α → List β) (K : ℕ)
    (hf : ∀ a ∈ l, (f a).length = K) : (l.flatMap f).length = l.length * K := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hf a (by simp), ih (fun x hx => hf x (by simp [hx]))]; ring
theorem getElem_flatMap_unif {α β : Type} (l : List α) (f : α → List β) (K : ℕ)
    (hf : ∀ a ∈ l, (f a).length = K) (i c : ℕ) (hi : i < l.length) (hc : c < K)
    (h : i * K + c < (l.flatMap f).length) :
    (l.flatMap f)[i * K + c] = (f l[i])[c]'(by rw [hf _ (List.getElem_mem hi)]; exact hc) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    simp only [List.flatMap_cons]
    have ha := hf a (by simp)
    rcases i with _ | i
    · simp only [zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by omega)]
    · have hl : (l.flatMap f).length = l.length * K :=
        length_flatMap_unif l f K (fun x hx => hf x (by simp [hx]))
      rw [List.getElem_append_right (by rw [ha]; nlinarith)]
      simp only [List.getElem_cons_succ]
      have e : (i + 1) * K + c - (f a).length = i * K + c := by rw [ha]; ring_nf; omega
      simp only [e]
      exact ih (fun x hx => hf x (by simp [hx])) i (by simpa using hi) (by rw [hl]; simp at hi; nlinarith)
theorem idx_decomp (p K : ℕ) : p = (p / K) * K + p % K := by
  rw [Nat.div_add_mod' p K]
theorem localOrder_length (K n : ℕ) : (localOrder K n).length = n * K := by
  unfold localOrder; rw [length_flatMap_unif _ _ K (by simp)]; simp
theorem vecOf_length {K n : ℕ} (z : LocalCol K n → ℤ) : (vecOf z).length = n * K := by
  simp [vecOf, localOrder_length]
theorem localOrder_getElem (K n : ℕ) (i : Fin n) (c : Fin K)
    (h : i.val * K + c.val < (localOrder K n).length) : (localOrder K n)[i.val * K + c.val] = (i, c) := by
  exact (getElem_flatMap_unif (List.finRange n) (fun i => (List.finRange K).map (i, ·)) K
    (by simp) i.val c.val (by simp) c.isLt (by simpa [localOrder] using h)).trans (by simp)
theorem vecOf_getElem {K n : ℕ} (z : LocalCol K n → ℤ) (i : Fin n) (c : Fin K)
    (h : i.val * K + c.val < (vecOf z).length) : (vecOf z)[i.val * K + c.val] = z (i, c) := by
  simp only [vecOf, List.getElem_map, localOrder_getElem]
theorem exists_idx {K n p : ℕ} (hK : 0 < K) (hp : p < n * K) :
    ∃ (i : Fin n) (c : Fin K), p = i.val * K + c.val :=
  ⟨⟨p / K, Nat.div_lt_of_lt_mul (by linarith [Nat.mul_comm n K])⟩, ⟨p % K, Nat.mod_lt _ hK⟩,
    by simp only; rw [Nat.div_add_mod']⟩
theorem eq_vecOf {K n : ℕ} (hK : 0 < K) (L : List ℤ) (z : LocalCol K n → ℤ)
    (hl : L.length = n * K)
    (he : ∀ (i : Fin n) (c : Fin K) (h : i.val * K + c.val < L.length), L[i.val * K + c.val] = z (i, c)) :
    L = vecOf z := by
  apply List.ext_getElem (by rw [hl, vecOf_length])
  intro p h1 h2
  obtain ⟨i, c, rfl⟩ := exists_idx (n := n) hK (hl ▸ h1)
  rw [he i c h1, vecOf_getElem]
theorem sum_flatMap' {α : Type} (l : List α) (g : α → List ℤ) :
    (l.flatMap g).sum = (l.map (fun a => (g a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]
theorem sum_localOrder {K n : ℕ} (f : LocalCol K n → ℤ) :
    ((localOrder K n).map f).sum = ∑ j, f j := by
  unfold localOrder
  rw [List.map_flatMap, sum_flatMap', Fintype.sum_prod_type, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [List.map_map, Fin.sum_univ_def]
  rfl
theorem dotL_map {α : Type} (l : List α) (f g : α → ℤ) :
    dotL (l.map f) (l.map g) = (l.map (fun a => f a * g a)).sum := by
  unfold dotL; rw [List.zip_map', List.map_map]; rfl
theorem dotL_vecOf {K n : ℕ} (u v : LocalCol K n → ℤ) :
    dotL (vecOf u) (vecOf v) = ∑ j, u j * v j := by
  unfold vecOf; rw [dotL_map, sum_localOrder]
theorem vsub_map {α : Type} (l : List α) (f g : α → ℤ) :
    vsub (l.map f) (l.map g) = l.map (fun a => f a - g a) := by
  unfold vsub; rw [List.zip_map', List.map_map]; rfl
theorem vadd_map {α : Type} (l : List α) (f g : α → ℤ) :
    vadd (l.map f) (l.map g) = l.map (fun a => f a + g a) := by
  unfold vadd; rw [List.zip_map', List.map_map]; rfl
theorem blk_flatMap {α : Type} (K : ℕ) (l : List α) (f : α → List ℤ)
    (hf : ∀ a ∈ l, (f a).length = K) (i : ℕ) (hi : i < l.length) :
    blk K (l.flatMap f) i = f l[i] := by
  unfold blk
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have ha := hf a (by simp)
    rcases i with _ | i
    · simp only [zero_mul, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    · simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [show (i + 1) * K = (f a).length + i * K by rw [ha]; ring, ← List.drop_drop,
        List.drop_left]
      exact ih (fun x hx => hf x (by simp [hx])) i (by simpa using hi)
theorem flatMap_finRange_val {β : Type} (n : ℕ) (H : ℕ → List β) :
    (List.finRange n).flatMap (fun i => H i.val) = (List.range n).flatMap H := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
theorem finRange3 {k : ℕ} (g : Fin (3 * k) → ℤ) (A B C : List ℤ) (hA : A.length = k)
    (hB : B.length = k) (hC : C.length = k)
    (h1 : ∀ c (h : c < k), g ⟨c, by omega⟩ = A[c]'(by omega))
    (h2 : ∀ c (h : c < k), g ⟨k + c, by omega⟩ = B[c]'(by omega))
    (h3 : ∀ c (h : c < k), g ⟨2 * k + c, by omega⟩ = C[c]'(by omega)) :
    (List.finRange (3 * k)).map g = A ++ B ++ C := by
  apply List.ext_getElem (by simp; omega)
  intro p hp1 hp2
  have hp : p < 3 * k := by simpa using hp1
  simp only [List.getElem_map, List.getElem_finRange]
  by_cases hpa : p < k
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
    have := h1 p hpa; simp only [Fin.cast_mk] at this ⊢; convert this using 2
  · by_cases hpb : p < 2 * k
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      have := h2 (p - k) (by omega)
      simp only [Fin.cast_mk] at this ⊢
      convert this using 2 <;> simp [hA] <;> omega
    · rw [List.getElem_append_right (by simp; omega)]
      have := h3 (p - 2 * k) (by omega)
      simp only [Fin.cast_mk] at this ⊢
      convert this using 2 <;> simp [hA, hB, hC] at * <;> omega
theorem le_foldl_max_acc (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ih _)
theorem le_foldl_max (l : List ℕ) (a x : ℕ) (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right _ _) (le_foldl_max_acc _ _)
    · exact ih _ hx
theorem foldl_max_le (l : List ℕ) (a B : ℕ) (ha : a ≤ B) (hl : ∀ x ∈ l, x ≤ B) :
    l.foldl max a ≤ B := by
  induction l generalizing a with
  | nil => simpa
  | cons y l ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le ha (hl y (by simp))) (fun x hx => hl x (by simp [hx]))
theorem vecOf_flat {K n : ℕ} (F : LocalCol K n → ℤ) :
    vecOf F = (List.finRange n).flatMap (fun i => (List.finRange K).map (fun c => F (i, c))) := by
  unfold vecOf localOrder; rw [List.map_flatMap]; simp [List.map_map, Function.comp_def]
theorem blockOrder_map {K n : ℕ} (F : BlockRow K n → ℤ) :
    (blockOrder K n).map F = (List.finRange K).map (fun r => F (none, r)) ++
      (List.finRange n).flatMap (fun i => (List.finRange K).map (fun r => F (some i, r))) := by
  unfold blockOrder; rw [List.map_append, List.map_flatMap]; simp [List.map_map, Function.comp_def]
theorem flatMap_succ {β : Type} {n : ℕ} (G : Fin (n + 1) → List β) (H : ℕ → List β) (L : List β)
    (hH : ∀ i : Fin n, G i.castSucc = H i.val) (hL : G (Fin.last n) = L) :
    (List.finRange (n + 1)).flatMap G = (List.range n).flatMap H ++ L := by
  rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
    List.flatMap_congr (fun i _ => hH i), flatMap_finRange_val]
  simp [hL]
theorem map_succ {β : Type} {n : ℕ} (G : Fin (n + 1) → β) (H : ℕ → β) (L : β)
    (hH : ∀ i : Fin n, G i.castSucc = H i.val) (hL : G (Fin.last n) = L) :
    (List.finRange (n + 1)).map G = (List.range n).map H ++ [L] := by
  rw [List.finRange_succ_last, List.map_append, List.map_map, ← List.map_coe_finRange_eq_range,
    List.map_map]
  simp only [List.map_cons, List.map_nil, hL]
  congr 1
  apply List.map_congr_left; intro i _; exact hH i
theorem matL_length {K : ℕ} (M : Matrix (Fin K) (Fin K) ℤ) : (matL M).length = K := by simp [matL]
theorem matL_getD {K : ℕ} (M : Matrix (Fin K) (Fin K) ℤ) (r : ℕ) (hr : r < K) :
    (matL M).getD r [] = (List.finRange K).map (fun c => M ⟨r, hr⟩ c) := by
  rw [List.getD_eq_getElem _ _ (by simp [matL]; exact hr)]; simp [matL]
theorem matL_getElem {K : ℕ} (M : Matrix (Fin K) (Fin K) ℤ) (r : ℕ) (h : r < (matL M).length) :
    (matL M)[r] = (List.finRange K).map (fun c => M ⟨r, by simpa [matL] using h⟩ c) := by
  simp [matL]
theorem unitRow_zero (K r : ℕ) : unitRow K r 0 = zerosL K := by
  simp [unitRow, zerosL, List.map_const']
theorem zerosL_add (a b : ℕ) : zerosL (a + b) = zerosL a ++ zerosL b := by
  simp only [zerosL, List.replicate_add]
theorem zerosL_two (K : ℕ) : zerosL (2 * K) = zerosL K ++ zerosL K := by
  rw [two_mul, zerosL_add]
theorem rep_two (K : ℕ) (S : ℤ) : List.replicate (2 * K) S = List.replicate K S ++ List.replicate K S := by
  rw [two_mul, List.replicate_add]
def bigBlock {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (s : ℤ) : Matrix (Fin (3 * k)) (Fin (3 * k)) ℤ :=
  fun r c => if h : r.val < k then
    ((if hc : c.val < k then M ⟨r, h⟩ ⟨c, hc⟩ else 0) +
      (if c.val = k + r.val then s else 0) - (if c.val = 2 * k + r.val then s else 0)) else 0
theorem matL_bigBlock {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (s : ℤ) :
    matL (bigBlock M s) = (List.range k).map (fun r => (matL M).getD r [] ++ unitRow k r s ++
      unitRow k r (-s)) ++ zeroRows k (2 * k) := by
  apply List.ext_getElem (by simp [matL, zeroRows]; omega)
  intro r h1 h2
  have hr : r < 3 * k := by simpa [matL] using h1
  rw [matL_getElem]
  by_cases hrk : r < k
  · rw [List.getElem_append_left (by simpa using hrk)]
    simp only [List.getElem_map, List.getElem_range]
    rw [matL_getD M r hrk]
    refine finRange3 _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
    · simp
    · simp [unitRow]
    · simp [unitRow]
    · intro c hc; simp [bigBlock, hrk, hc]; omega
    · intro c hc; simp [bigBlock, hrk, unitRow]
      try split_ifs
      all_goals omega
    · intro c hc; simp [bigBlock, hrk, unitRow]
      try split_ifs
      all_goals omega
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [zeroRows, List.getElem_replicate]
    apply List.ext_getElem (by simp [zerosL])
    intro c _ _
    simp [bigBlock, hrk, zerosL]
theorem auxB_eq {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) : auxB k (matL M) = matL (bigBlock M 0) := by
  simp only [matL_bigBlock, auxB, neg_zero, unitRow_zero, zerosL_two, List.append_assoc]
theorem auxD_eq {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) : auxD k (matL M) = matL (bigBlock M 1) := by
  rw [matL_bigBlock, auxD]
theorem auxBn_eq (k : ℕ) : auxBn k = matL (bigBlock (0 : Matrix (Fin k) (Fin k) ℤ) 1) := by
  rw [matL_bigBlock, auxBn]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [matL_getD _ r (by simpa using hr)]
  simp [zerosL, List.map_const']
theorem zeroRows_eq (k : ℕ) : zeroRows k (3 * k) = matL (bigBlock (0 : Matrix (Fin k) (Fin k) ℤ) 0) := by
  rw [matL_bigBlock, neg_zero]
  have : (List.range k).map (fun r => (matL (0 : Matrix (Fin k) (Fin k) ℤ)).getD r [] ++
      unitRow k r 0 ++ unitRow k r 0) = List.replicate k (zerosL (3 * k)) := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp, ?_⟩
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    rw [matL_getD _ r (by simpa using hr), unitRow_zero]
    simp [zerosL, List.map_const']; ring_nf
  rw [this, zeroRows, zeroRows, ← List.replicate_add]; congr 1; omega
section aux
variable {k n : ℕ}
def auxb (Q : BoundedNFold k n) : BlockRow (3 * k) (n + 1) → ℤ
  | (none, r) => if h : r.val < k then Q.b (none, ⟨r, h⟩) else 0
  | (some i, r) => if h : r.val < k ∧ i.val < n then Q.b (some ⟨i, h.2⟩, ⟨r, h.1⟩) else 0
def auxQ (Q : BoundedNFold k n) (S : ℤ) : BoundedNFold (3 * k) (n + 1) where
  blocks := ⟨fun i => if h : i.val < n then bigBlock (Q.blocks.B ⟨i, h⟩) 0 else bigBlock 0 1,
    fun i => if h : i.val < n then bigBlock (Q.blocks.D ⟨i, h⟩) 1 else bigBlock 0 0⟩
  b := auxb Q
  c := fun j => if j.2.val < k then 0 else 1
  lower := fun j => if h : j.1.val < n ∧ j.2.val < k then Q.lower (⟨j.1, h.1⟩, ⟨j.2, h.2⟩) else 0
  upper := fun j => if h : j.1.val < n then
      (if hc : j.2.val < k then Q.upper (⟨j.1, h⟩, ⟨j.2, hc⟩) else S)
    else (if j.2.val < k then 0 else S)
theorem iD_K (Q : BoundedNFold k n) : (instData Q).K = k := rfl
theorem iD_n (Q : BoundedNFold k n) : (instData Q).n = n := rfl
theorem iD_Bs (Q : BoundedNFold k n) : (instData Q).Bs = (List.finRange n).map (fun i => matL (Q.blocks.B i)) := rfl
theorem iD_Ds (Q : BoundedNFold k n) : (instData Q).Ds = (List.finRange n).map (fun i => matL (Q.blocks.D i)) := rfl
theorem iD_b (Q : BoundedNFold k n) : (instData Q).b = (blockOrder k n).map Q.b := rfl
theorem iD_c (Q : BoundedNFold k n) : (instData Q).c = vecOf Q.c := rfl
theorem iD_lo (Q : BoundedNFold k n) : (instData Q).lo = vecOf Q.lower := rfl
theorem iD_hi (Q : BoundedNFold k n) : (instData Q).hi = vecOf Q.upper := rfl
theorem iD_Kc (Q : BoundedNFold k n) : (instData Q).Kc = k := by
  simp only [Inst.Kc, iD_K, iD_b, List.length_map]
  unfold blockOrder; simp
theorem iD_nc (Q : BoundedNFold k n) : (instData Q).nc = n := by
  simp only [Inst.nc, iD_n, iD_Bs, List.length_map, List.length_finRange, min_self]
theorem getD_finRange_map {β : Type} {n : ℕ} (F : Fin n → β) (i : Fin n) (d : β) :
    ((List.finRange n).map F).getD i.val d = F i := by
  rw [List.getD_eq_getElem _ _ (by simp)]; simp
theorem blk_vecOf {K n : ℕ} (F : LocalCol K n → ℤ) (i : Fin n) :
    blk K (vecOf F) i.val = (List.finRange K).map (fun c => F (i, c)) := by
  rw [vecOf_flat, blk_flatMap K _ _ (by simp) i.val (by simp)]; simp
theorem bdata_take (Q : BoundedNFold k n) :
    ((blockOrder k n).map Q.b).take k = (List.finRange k).map (fun r => Q.b (none, r)) := by
  rw [blockOrder_map, List.take_left' (by simp)]
theorem bdata_blk (Q : BoundedNFold k n) (i : Fin n) :
    ((((blockOrder k n).map Q.b).drop (k + i.val * k)).take k) =
      (List.finRange k).map (fun r => Q.b (some i, r)) := by
  rw [← List.drop_drop, blockOrder_map, List.drop_left' (by simp)]
  have := blk_flatMap k (List.finRange n) (fun i => (List.finRange k).map (fun r => Q.b (some i, r)))
    (by simp) i.val (by simp)
  simpa [blk] using this
theorem auxInst_eq (Q : BoundedNFold k n) :
    auxInst (instData Q) = instData (auxQ Q (slackBound (instData Q))) := by
  have hKc := iD_Kc Q
  have hnc := iD_nc Q
  unfold auxInst
  simp only [hKc, hnc]
  set S := slackBound (instData Q)
  simp only [instData, Prod.mk.injEq]
  simp only [Inst.Bs, Inst.Ds, Inst.b, Inst.lo, Inst.hi]
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · symm
    apply map_succ
    · intro i
      simp only [auxQ, Fin.val_castSucc, i.isLt, dite_true]
      rw [getD_finRange_map, auxB_eq]
    · simp [auxQ, auxBn_eq]
  · symm
    apply map_succ
    · intro i
      simp only [auxQ, Fin.val_castSucc, i.isLt, dite_true]
      rw [getD_finRange_map, auxD_eq]
    · simp [auxQ, zeroRows_eq]
  · symm
    rw [blockOrder_map, bdata_take]
    refine Eq.trans ?_ (List.append_assoc _ _ _).symm
    congr 1
    · rw [zerosL_two, ← List.append_assoc]
      refine finRange3 _ _ _ _ (by simp) (by simp [zerosL]) (by simp [zerosL]) ?_ ?_ ?_
      · intro c hc; simp [auxQ, auxb, hc]
      · intro c hc; simp [auxQ, auxb, zerosL]
      · intro c hc; simp [auxQ, auxb, zerosL]; omega
    · apply flatMap_succ
      · intro i
        rw [bdata_blk Q i, zerosL_two, ← List.append_assoc]
        refine finRange3 _ _ _ _ (by simp) (by simp [zerosL]) (by simp [zerosL]) ?_ ?_ ?_
        · intro c hc; simp [auxQ, auxb, hc]
        · intro c hc; simp [auxQ, auxb, zerosL]
        · intro c hc; simp [auxQ, auxb, zerosL]; omega
      · apply List.ext_getElem (by simp [zerosL])
        intro p _ _
        simp [auxQ, auxb, zerosL]
  · symm
    rw [vecOf_flat]
    apply flatMap_succ
    · intro i
      rw [rep_two, ← List.append_assoc]
      refine finRange3 _ _ _ _ (by simp [zerosL]) (by simp) (by simp) ?_ ?_ ?_
      · intro c hc; simp [auxQ, hc, zerosL]
      · intro c hc; simp [auxQ]
      · intro c hc; simp [auxQ]; omega
    · rw [rep_two, ← List.append_assoc]
      refine finRange3 _ _ _ _ (by simp [zerosL]) (by simp) (by simp) ?_ ?_ ?_
      · intro c hc; simp [auxQ, hc, zerosL]
      · intro c hc; simp [auxQ]
      · intro c hc; simp [auxQ]; omega
  · symm
    rw [vecOf_flat]
    apply flatMap_succ
    · intro i
      rw [blk_vecOf, zerosL_two, ← List.append_assoc]
      refine finRange3 _ _ _ _ (by simp) (by simp [zerosL]) (by simp [zerosL]) ?_ ?_ ?_
      · intro c hc; simp [auxQ, hc]
      · intro c hc; simp [auxQ, zerosL]
      · intro c hc; simp [auxQ, zerosL]; omega
    · apply List.ext_getElem (by simp [zerosL])
      intro p _ _
      simp [auxQ, zerosL]
  · symm
    rw [vecOf_flat]
    apply flatMap_succ
    · intro i
      rw [blk_vecOf, rep_two, ← List.append_assoc]
      refine finRange3 _ _ _ _ (by simp) (by simp) (by simp) ?_ ?_ ?_
      · intro c hc; simp [auxQ, hc]
      · intro c hc; simp [auxQ]
      · intro c hc; simp [auxQ]; omega
    · rw [rep_two, ← List.append_assoc]
      refine finRange3 _ _ _ _ (by simp [zerosL]) (by simp) (by simp) ?_ ?_ ?_
      · intro c hc; simp [auxQ, hc, zerosL]
      · intro c hc; simp [auxQ]
      · intro c hc; simp [auxQ]; omega
end aux
theorem sum_fin_restrict {m k : ℕ} (hk : k ≤ m) (G : Fin m → ℤ)
    (hG : ∀ c : Fin m, k ≤ c.val → G c = 0) : ∑ c, G c = ∑ c : Fin k, G (Fin.castLE hk c) := by
  symm
  have e : ∑ c : Fin k, G (Fin.castLE hk c) = ∑ x ∈ Finset.univ.map (Fin.castLEEmb hk), G x := by
    rw [Finset.sum_map]; rfl
  rw [e]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro c _ hc
  apply hG
  by_contra h
  push Not at h
  exact hc (Finset.mem_map.2 ⟨⟨c, h⟩, Finset.mem_univ _, by ext; simp⟩)
theorem sum_ite_val {m : ℕ} (a : ℕ) (ha : a < m) (z : Fin m → ℤ) (s : ℤ) :
    ∑ c : Fin m, (if c.val = a then s else 0) * z c = s * z ⟨a, ha⟩ := by
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro b _ hb
    have : b.val ≠ a := fun h => hb (Fin.ext h)
    simp [this]
  · simp
theorem bigBlock_row {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (s : ℤ) (r : Fin (3 * k))
    (z : Fin (3 * k) → ℤ) :
    ∑ c, bigBlock M s r c * z c = if h : r.val < k then
      (∑ c : Fin k, M ⟨r, h⟩ c * z (Fin.castLE (by omega) c)) +
        s * (z ⟨k + r.val, by omega⟩ - z ⟨2 * k + r.val, by omega⟩) else 0 := by
  by_cases h : r.val < k
  · rw [dif_pos h]
    simp only [bigBlock, dif_pos h, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_ite_val _ (by omega), sum_ite_val _ (by omega), mul_sub]
    rw [sum_fin_restrict (by omega : k ≤ 3 * k) _
      (fun c hc => by simp [show ¬ c.val < k by omega])]
    simp only [Fin.val_castLE, Fin.is_lt, dite_true, Fin.eta]
    ring
  · simp [bigBlock, h]
section rows
variable {k n : ℕ}
theorem orig_row_none (Q : BoundedNFold k n) (y : LocalCol k n → ℤ) (r : Fin k) :
    Q.program.matrix.mulVec y (none, r) = ∑ i, ∑ c, Q.blocks.B i r c * y (i, c) := by
  simp only [Matrix.mulVec, dotProduct, BoundedNFold.program, NFold.matrix]
  rw [Fintype.sum_prod_type]
theorem orig_row_some (Q : BoundedNFold k n) (y : LocalCol k n → ℤ) (i : Fin n) (r : Fin k) :
    Q.program.matrix.mulVec y (some i, r) = ∑ c, Q.blocks.D i r c * y (i, c) := by
  simp only [Matrix.mulVec, dotProduct, BoundedNFold.program, NFold.matrix]
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp
theorem aux_row_none (Q : BoundedNFold k n) (S : ℤ) (z : LocalCol (3 * k) (n + 1) → ℤ)
    (r : Fin (3 * k)) :
    (auxQ Q S).program.matrix.mulVec z (none, r) = if h : r.val < k then
      (∑ i : Fin n, ∑ c : Fin k, Q.blocks.B i ⟨r, h⟩ c * z (i.castSucc, Fin.castLE (by omega) c)) +
        (z (Fin.last n, ⟨k + r.val, by omega⟩) - z (Fin.last n, ⟨2 * k + r.val, by omega⟩))
      else 0 := by
  simp only [Matrix.mulVec, dotProduct, BoundedNFold.program, NFold.matrix]
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp only [auxQ, Fin.val_castSucc, Fin.is_lt, dite_true, Fin.val_last, lt_irrefl, dite_false]
  simp only [bigBlock_row]
  by_cases h : r.val < k
  · simp only [dif_pos h]
    simp
  · simp [h]
theorem aux_row_some (Q : BoundedNFold k n) (S : ℤ) (z : LocalCol (3 * k) (n + 1) → ℤ)
    (i : Fin (n + 1)) (r : Fin (3 * k)) :
    (auxQ Q S).program.matrix.mulVec z (some i, r) = if h : r.val < k ∧ i.val < n then
      (∑ c : Fin k, Q.blocks.D ⟨i, h.2⟩ ⟨r, h.1⟩ c * z (i, Fin.castLE (by omega) c)) +
        (z (i, ⟨k + r.val, by omega⟩) - z (i, ⟨2 * k + r.val, by omega⟩))
      else 0 := by
  simp only [Matrix.mulVec, dotProduct, BoundedNFold.program, NFold.matrix]
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [if_true]
  by_cases hi : i.val < n
  · simp only [auxQ, dif_pos hi, bigBlock_row]
    by_cases h : r.val < k
    · simp [h, hi]
    · simp [h]
  · simp only [auxQ, dif_neg hi, bigBlock_row]
    simp [hi]
theorem feasible_iff (P : BoundedNFold k n) (z : LocalCol k n → ℤ) :
    Feasible P.program z ↔ P.program.matrix.mulVec z = P.b ∧ ∀ j, P.lower j ≤ z j ∧ z j ≤ P.upper j := by
  simp only [Feasible, InBounds, BoundedNFold.program, Option.some.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun j => ⟨h2 j _ rfl, h3 j _ rfl⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j a ha => ha ▸ (h2 j).1, fun j a ha => ha ▸ (h2 j).2⟩
end rows
section start
variable {k n : ℕ}
def res0f (Q : BoundedNFold k n) (r : Fin k) : ℤ :=
  Q.b (none, r) - ∑ i, ∑ c, Q.blocks.B i r c * Q.lower (i, c)
def resif (Q : BoundedNFold k n) (i : Fin n) (r : Fin k) : ℤ :=
  Q.b (some i, r) - ∑ c, Q.blocks.D i r c * Q.lower (i, c)
def za0 (Q : BoundedNFold k n) : LocalCol (3 * k) (n + 1) → ℤ := fun j =>
  if hc : j.2.val < k then (if hi : j.1.val < n then Q.lower (⟨j.1, hi⟩, ⟨j.2, hc⟩) else 0)
  else if hc2 : j.2.val < 2 * k then
    (if hi : j.1.val < n then max (resif Q ⟨j.1, hi⟩ ⟨j.2 - k, by omega⟩) 0
      else max (res0f Q ⟨j.2 - k, by omega⟩) 0)
  else
    (if hi : j.1.val < n then max (-resif Q ⟨j.1, hi⟩ ⟨j.2 - 2 * k, by omega⟩) 0
      else max (-res0f Q ⟨j.2 - 2 * k, by omega⟩) 0)
theorem mvL_matL {K : ℕ} (M : Matrix (Fin K) (Fin K) ℤ) (g : Fin K → ℤ) :
    mvL (matL M) ((List.finRange K).map g) = (List.finRange K).map (fun r => ∑ c, M r c * g c) := by
  unfold mvL matL
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp, dotL_map, Fin.sum_univ_def]
theorem resI_eq (Q : BoundedNFold k n) (i : Fin n) :
    resI (instData Q) i.val = (List.finRange k).map (resif Q i) := by
  unfold resI
  simp only [iD_Kc]
  rw [iD_b, bdata_blk, iD_Ds, getD_finRange_map, iD_lo, blk_vecOf, mvL_matL, vsub_map]
  rfl
theorem res0_eq (Q : BoundedNFold k n) :
    res0 (instData Q) = (List.finRange k).map (res0f Q) := by
  unfold res0
  simp only [iD_Kc, iD_nc]
  have key : ∀ m ≤ n, (List.range m).foldl (fun acc i => vadd acc (mvL ((instData Q).Bs.getD i [])
      (blk k (instData Q).lo i))) (zerosL k) = (List.finRange k).map (fun r =>
        ∑ i ∈ Finset.range m, if h : i < n then ∑ c, Q.blocks.B ⟨i, h⟩ r c * Q.lower (⟨i, h⟩, c)
          else 0) := by
    intro m hm
    induction m with
    | zero => simp [zerosL, List.map_const']
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      have e1 : (instData Q).Bs.getD m [] = matL (Q.blocks.B ⟨m, by omega⟩) := by
        rw [iD_Bs]; exact getD_finRange_map _ ⟨m, by omega⟩ _
      have e2 : blk k (instData Q).lo m = (List.finRange k).map (fun c => Q.lower (⟨m, by omega⟩, c)) := by
        rw [iD_lo]; exact blk_vecOf _ ⟨m, by omega⟩
      rw [e1, e2, mvL_matL, vadd_map]
      apply List.map_congr_left
      intro r _
      rw [Finset.sum_range_succ, dif_pos (by omega)]
  rw [key n le_rfl, iD_b, bdata_take, vsub_map]
  apply List.map_congr_left
  intro r _
  simp only [res0f]
  congr 1
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [dif_pos i.isLt]
theorem auxStart_eq (Q : BoundedNFold k n) : auxStart (instData Q) = vecOf (za0 Q) := by
  unfold auxStart
  simp only [iD_Kc, iD_nc]
  rw [vecOf_flat]
  symm
  apply flatMap_succ
  · intro i
    rw [iD_lo, blk_vecOf, resI_eq]
    simp only [posL, negL, List.map_map]
    refine finRange3 _ _ _ _ (by simp) (by simp) (by simp) ?_ ?_ ?_
    · intro c hc; simp [za0, hc]
    · intro c hc; simp [za0, show ¬ k + c < k by omega, show k + c < 2 * k by omega]
    · intro c hc; simp [za0, show ¬ 2 * k + c < k by omega, show ¬ 2 * k + c < 2 * k by omega]
  · rw [res0_eq]
    simp only [posL, negL, List.map_map]
    refine finRange3 _ _ _ _ (by simp [zerosL]) (by simp) (by simp) ?_ ?_ ?_
    · intro c hc; simp [za0, hc, zerosL]
    · intro c hc; simp [za0, show ¬ k + c < k by omega, show k + c < 2 * k by omega]
    · intro c hc; simp [za0, show ¬ 2 * k + c < k by omega, show ¬ 2 * k + c < 2 * k by omega]
end start
section slack
variable {k n : ℕ}
theorem sumAbs_nonneg (l : List ℤ) : 0 ≤ sumAbs l :=
  List.sum_nonneg (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg y)
theorem abs_le_sumAbs (l : List ℤ) (x : ℤ) (hx : x ∈ l) : |x| ≤ sumAbs l :=
  List.single_le_sum (fun y hy => by obtain ⟨z, _, rfl⟩ := List.mem_map.1 hy; exact abs_nonneg z)
    _ (List.mem_map.2 ⟨x, hx, rfl⟩)
theorem mem_localOrder {K n : ℕ} (j : LocalCol K n) : j ∈ localOrder K n := by
  simp [localOrder]
theorem mem_blockOrder {K n : ℕ} (j : BlockRow K n) : j ∈ blockOrder K n := by
  rcases j with ⟨_ | i, r⟩ <;> simp [blockOrder]
theorem sumAbs_vecOf {K n : ℕ} (f : LocalCol K n → ℤ) : sumAbs (vecOf f) = ∑ j, |f j| := by
  unfold sumAbs vecOf; rw [List.map_map]; exact sum_localOrder _
def ent (I : Inst) : List ℤ := ((I.Bs ++ I.Ds).flatMap id).flatMap id
theorem B_mem_ent (Q : BoundedNFold k n) (i : Fin n) (r c : Fin k) :
    Q.blocks.B i r c ∈ ent (instData Q) := by
  simp only [ent, List.mem_flatMap, id, List.mem_append, iD_Bs, iD_Ds, List.mem_map]
  exact ⟨(List.finRange k).map (fun c => Q.blocks.B i r c),
    ⟨matL (Q.blocks.B i), Or.inl ⟨i, List.mem_finRange _, rfl⟩,
      by simp only [matL, List.mem_map]; exact ⟨r, List.mem_finRange _, rfl⟩⟩,
    List.mem_map.2 ⟨c, List.mem_finRange _, rfl⟩⟩
theorem D_mem_ent (Q : BoundedNFold k n) (i : Fin n) (r c : Fin k) :
    Q.blocks.D i r c ∈ ent (instData Q) := by
  simp only [ent, List.mem_flatMap, id, List.mem_append, iD_Bs, iD_Ds, List.mem_map]
  exact ⟨(List.finRange k).map (fun c => Q.blocks.D i r c),
    ⟨matL (Q.blocks.D i), Or.inr ⟨i, List.mem_finRange _, rfl⟩,
      by simp only [matL, List.mem_map]; exact ⟨r, List.mem_finRange _, rfl⟩⟩,
    List.mem_map.2 ⟨c, List.mem_finRange _, rfl⟩⟩
theorem mem_ent (Q : BoundedNFold k n) (x : ℤ) (hx : x ∈ ent (instData Q)) :
    ∃ i r c, x = Q.blocks.B i r c ∨ x = Q.blocks.D i r c := by
  simp only [ent, List.mem_flatMap, id, List.mem_append, iD_Bs, iD_Ds, List.mem_map] at hx
  obtain ⟨row, ⟨M, hM, hrow⟩, hx⟩ := hx
  rcases hM with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
  · simp only [matL, List.mem_map] at hrow
    obtain ⟨r, _, rfl⟩ := hrow
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    exact ⟨i, r, c, Or.inl rfl⟩
  · simp only [matL, List.mem_map] at hrow
    obtain ⟨r, _, rfl⟩ := hrow
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    exact ⟨i, r, c, Or.inr rfl⟩
theorem slack_eq (Q : BoundedNFold k n) : slackBound (instData Q) =
    sumAbs ((blockOrder k n).map Q.b) + sumAbs (ent (instData Q)) *
      ((∑ j, |Q.lower j|) + ∑ j, |Q.upper j|) := by
  unfold slackBound; rw [iD_lo, iD_hi, sumAbs_vecOf, sumAbs_vecOf]; rfl
theorem slack_nonneg (Q : BoundedNFold k n) : 0 ≤ slackBound (instData Q) := by
  rw [slack_eq]
  have := sumAbs_nonneg ((blockOrder k n).map Q.b)
  have := sumAbs_nonneg (ent (instData Q))
  have : 0 ≤ ∑ j, |Q.lower j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have : 0 ≤ ∑ j, |Q.upper j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  positivity
theorem res_aux (Q : BoundedNFold k n) (bv : ℤ) (hb : bv ∈ (blockOrder k n).map Q.b)
    (T : Finset (LocalCol k n)) (M : LocalCol k n → ℤ) (hM : ∀ j, M j ∈ ent (instData Q)) :
    |bv - ∑ j ∈ T, M j * Q.lower j| ≤ slackBound (instData Q) := by
  rw [slack_eq]
  set E := sumAbs (ent (instData Q))
  have hE : ∀ j, |M j| ≤ E := fun j => abs_le_sumAbs _ _ (hM j)
  have h1 : |bv| ≤ sumAbs ((blockOrder k n).map Q.b) := abs_le_sumAbs _ _ hb
  have h2 : |∑ j ∈ T, M j * Q.lower j| ≤ E * ∑ j, |Q.lower j| := by
    calc |∑ j ∈ T, M j * Q.lower j| ≤ ∑ j ∈ T, |M j * Q.lower j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ T, E * |Q.lower j| := by
          apply Finset.sum_le_sum; intro j _; rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hE j) (abs_nonneg _)
      _ = E * ∑ j ∈ T, |Q.lower j| := by rw [Finset.mul_sum]
      _ ≤ E * ∑ j, |Q.lower j| := by
          apply mul_le_mul_of_nonneg_left _ (sumAbs_nonneg _)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => abs_nonneg _)
  have hE0 : 0 ≤ E := sumAbs_nonneg _
  have : 0 ≤ ∑ j, |Q.upper j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  calc |bv - ∑ j ∈ T, M j * Q.lower j| ≤ |bv| + |∑ j ∈ T, M j * Q.lower j| := abs_sub _ _
    _ ≤ _ := by nlinarith
theorem res0f_bound (Q : BoundedNFold k n) (r : Fin k) :
    |res0f Q r| ≤ slackBound (instData Q) := by
  have := res_aux Q (Q.b (none, r)) (List.mem_map.2 ⟨_, mem_blockOrder _, rfl⟩) Finset.univ
    (fun j => Q.blocks.B j.1 r j.2) (fun j => B_mem_ent Q _ _ _)
  rw [res0f, ← Fintype.sum_prod_type']; exact this
theorem resif_bound (Q : BoundedNFold k n) (i : Fin n) (r : Fin k) :
    |resif Q i r| ≤ slackBound (instData Q) := by
  have := res_aux Q (Q.b (some i, r)) (List.mem_map.2 ⟨_, mem_blockOrder _, rfl⟩)
    (Finset.univ.map ⟨fun c => (i, c), fun a b h => by simpa using h⟩)
    (fun j => Q.blocks.D i r j.2) (fun j => D_mem_ent Q _ _ _)
  rw [Finset.sum_map] at this
  exact this
end slack
section phase1
variable {k n : ℕ}
theorem posneg (x : ℤ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
theorem za0_feasible (Q : BoundedNFold k n) (hbox : ∀ j, Q.lower j ≤ Q.upper j) :
    Feasible (auxQ Q (slackBound (instData Q))).program (za0 Q) := by
  rw [feasible_iff]
  have hS0 := slack_nonneg Q
  have hr0 := res0f_bound Q
  have hri := resif_bound Q
  constructor
  · funext ⟨o, r⟩
    rcases o with _ | i
    · rw [aux_row_none]
      by_cases h : r.val < k
      · rw [dif_pos h]
        simp only [auxQ, auxb, dif_pos h]
        have e1 : ∀ (i : Fin n) (c : Fin k), za0 Q (i.castSucc, Fin.castLE (by omega) c) =
            Q.lower (i, c) := by
          intro i c; simp [za0]
        simp only [e1]
        have e2 : za0 Q (Fin.last n, ⟨k + r.val, by omega⟩) = max (res0f Q ⟨r, h⟩) 0 := by
          simp [za0, show ¬ k + r.val < k by omega, show k + r.val < 2 * k by omega]
        have e3 : za0 Q (Fin.last n, ⟨2 * k + r.val, by omega⟩) = max (-res0f Q ⟨r, h⟩) 0 := by
          simp [za0, show ¬ 2 * k + r.val < k by omega, show ¬ 2 * k + r.val < 2 * k by omega]
        rw [e2, e3, posneg, res0f]; ring
      · rw [dif_neg h]; simp [auxQ, auxb, h]
    · rw [aux_row_some]
      by_cases h : r.val < k ∧ i.val < n
      · rw [dif_pos h]
        simp only [auxQ, auxb, dif_pos h]
        have e1 : ∀ c : Fin k, za0 Q (i, Fin.castLE (by omega) c) = Q.lower (⟨i, h.2⟩, c) := by
          intro c; simp [za0, h.2]
        simp only [e1]
        have e2 : za0 Q (i, ⟨k + r.val, by omega⟩) = max (resif Q ⟨i, h.2⟩ ⟨r, h.1⟩) 0 := by
          simp [za0, show ¬ k + r.val < k by omega, show k + r.val < 2 * k by omega, h.2]
        have e3 : za0 Q (i, ⟨2 * k + r.val, by omega⟩) = max (-resif Q ⟨i, h.2⟩ ⟨r, h.1⟩) 0 := by
          simp [za0, show ¬ 2 * k + r.val < k by omega, show ¬ 2 * k + r.val < 2 * k by omega, h.2]
        rw [e2, e3, posneg, resif]; ring
      · rw [dif_neg h]; simp only [auxQ, auxb]; rw [dif_neg h]
  · rintro ⟨i, c⟩
    by_cases hc : c.val < k
    · by_cases hi : i.val < n
      · simp only [auxQ, za0, hc, hi, and_self, ↓reduceDIte]; exact ⟨le_rfl, hbox _⟩
      · simp only [auxQ, za0, hc, hi, false_and, and_false, ↓reduceDIte, ↓reduceIte]
        exact ⟨le_rfl, le_rfl⟩
    · by_cases hc2 : c.val < 2 * k
      · by_cases hi : i.val < n
        · simp only [auxQ, za0, hc, hi, hc2, and_false, ↓reduceDIte]
          exact ⟨le_max_right _ _, max_le (le_trans (le_abs_self _) (hri _ _)) hS0⟩
        · simp only [auxQ, za0, hc, hi, hc2, and_false, false_and, ↓reduceDIte, ↓reduceIte]
          exact ⟨le_max_right _ _, max_le (le_trans (le_abs_self _) (hr0 _)) hS0⟩
      · by_cases hi : i.val < n
        · simp only [auxQ, za0, hc, hi, hc2, and_false, ↓reduceDIte]
          exact ⟨le_max_right _ _, max_le (le_trans (neg_le_abs _) (hri _ _)) hS0⟩
        · simp only [auxQ, za0, hc, hi, hc2, and_false, false_and, ↓reduceDIte, ↓reduceIte]
          exact ⟨le_max_right _ _, max_le (le_trans (neg_le_abs _) (hr0 _)) hS0⟩
def zlift (y : LocalCol k n → ℤ) : LocalCol (3 * k) (n + 1) → ℤ := fun j =>
  if h : j.1.val < n ∧ j.2.val < k then y (⟨j.1, h.1⟩, ⟨j.2, h.2⟩) else 0
theorem zlift_feasible (Q : BoundedNFold k n) (S : ℤ) (hS : 0 ≤ S) (y : LocalCol k n → ℤ)
    (hy : Feasible Q.program y) : Feasible (auxQ Q S).program (zlift y) := by
  rw [feasible_iff] at hy ⊢
  obtain ⟨hy1, hy2⟩ := hy
  constructor
  · funext ⟨o, r⟩
    rcases o with _ | i
    · rw [aux_row_none]
      by_cases h : r.val < k
      · rw [dif_pos h]
        simp only [auxQ, auxb, dif_pos h]
        have := congrFun hy1 (none, ⟨r, h⟩)
        rw [orig_row_none] at this
        rw [← this]
        simp [zlift, show ¬ k + r.val < k by omega, show ¬ 2 * k + r.val < k by omega]
      · rw [dif_neg h]; simp [auxQ, auxb, h]
    · rw [aux_row_some]
      by_cases h : r.val < k ∧ i.val < n
      · rw [dif_pos h]
        simp only [auxQ, auxb, dif_pos h]
        have := congrFun hy1 (some ⟨i, h.2⟩, ⟨r, h.1⟩)
        rw [orig_row_some] at this
        rw [← this]
        simp [zlift, show ¬ k + r.val < k by omega, show ¬ 2 * k + r.val < k by omega, h.2]
      · rw [dif_neg h]; simp only [auxQ, auxb]; rw [dif_neg h]
  · rintro ⟨i, c⟩
    simp only [auxQ, zlift]
    split_ifs <;>
    first
    | exact hy2 _
    | exact ⟨le_rfl, le_rfl⟩
    | exact ⟨le_rfl, hS⟩
    | omega
theorem zlift_obj (Q : BoundedNFold k n) (S : ℤ) (y : LocalCol k n → ℤ) :
    Objective (auxQ Q S).program (zlift y) = 0 := by
  unfold Objective
  apply Finset.sum_eq_zero
  rintro ⟨i, c⟩ _
  simp only [BoundedNFold.program, auxQ, zlift]
  split_ifs <;> simp_all
theorem aux_obj_term_nonneg (Q : BoundedNFold k n) (S : ℤ) (z : LocalCol (3 * k) (n + 1) → ℤ)
    (hz : Feasible (auxQ Q S).program z) (j : LocalCol (3 * k) (n + 1)) :
    0 ≤ (auxQ Q S).program.cost j * z j := by
  rw [feasible_iff] at hz
  have := (hz.2 j).1
  simp only [BoundedNFold.program, auxQ] at this ⊢
  split_ifs with h
  · simp
  · rw [dif_neg (by omega)] at this; simpa using this
theorem aux_obj_nonneg (Q : BoundedNFold k n) (S : ℤ) (z : LocalCol (3 * k) (n + 1) → ℤ)
    (hz : Feasible (auxQ Q S).program z) : 0 ≤ Objective (auxQ Q S).program z :=
  Finset.sum_nonneg (fun j _ => aux_obj_term_nonneg Q S z hz j)
theorem aux_obj_zero (Q : BoundedNFold k n) (S : ℤ) (z : LocalCol (3 * k) (n + 1) → ℤ)
    (hz : Feasible (auxQ Q S).program z) (h0 : Objective (auxQ Q S).program z = 0)
    (j : LocalCol (3 * k) (n + 1)) (hj : k ≤ j.2.val) : z j = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => aux_obj_term_nonneg Q S z hz j)).1 h0 j
    (Finset.mem_univ _)
  simpa [BoundedNFold.program, auxQ, show ¬ j.2.val < k by omega] using this
def projz (za : LocalCol (3 * k) (n + 1) → ℤ) : LocalCol k n → ℤ := fun j =>
  za (j.1.castSucc, Fin.castLE (by omega) j.2)
theorem projL_eq (hk : 0 < k) (za : LocalCol (3 * k) (n + 1) → ℤ) :
    projL k n (vecOf za) = vecOf (projz za) := by
  unfold projL
  rw [vecOf_flat (projz za), ← flatMap_finRange_val]
  apply List.flatMap_congr
  intro i _
  have e : (List.drop (i.val * (3 * k)) (vecOf za)).take k =
      (blk (3 * k) (vecOf za) i.val).take k := by
    simp only [blk, List.take_take]; congr 1; omega
  rw [e, vecOf_flat, blk_flatMap (3 * k) _ _ (by simp) i.val (by simp)]
  apply List.ext_getElem (by simp; omega)
  intro p h1 h2
  simp [projz]
  try rfl
theorem projz_feasible (Q : BoundedNFold k n) (S : ℤ) (za : LocalCol (3 * k) (n + 1) → ℤ)
    (hz : Feasible (auxQ Q S).program za) (h0 : ∀ j : LocalCol (3 * k) (n + 1), k ≤ j.2.val → za j = 0) :
    Feasible Q.program (projz za) := by
  rw [feasible_iff] at hz ⊢
  obtain ⟨hz1, hz2⟩ := hz
  constructor
  · funext ⟨o, r⟩
    rcases o with _ | i
    · rw [orig_row_none]
      have := congrFun hz1 (none, Fin.castLE (by omega) r)
      rw [aux_row_none, dif_pos (by simp)] at this
      simp only [auxQ, auxb, Fin.val_castLE, r.isLt, dite_true] at this
      rw [h0 _ (by simp), h0 _ (by simp; omega)] at this
      rw [← this]; simp [projz]
    · rw [orig_row_some]
      have := congrFun hz1 (some i.castSucc, Fin.castLE (by omega) r)
      rw [aux_row_some, dif_pos (by simp)] at this
      simp only [auxQ, auxb, Fin.val_castLE, Fin.val_castSucc, r.isLt, i.isLt, and_self,
        dite_true] at this
      rw [h0 _ (by simp), h0 _ (by simp; omega)] at this
      rw [← this]; simp [projz]
  · rintro ⟨i, c⟩
    have := hz2 (i.castSucc, Fin.castLE (by omega) c)
    simpa [auxQ, projz] using this
end phase1
section params
variable {k n : ℕ}
theorem wL_instData {K n : ℕ} (P : BoundedNFold K n) :
    wL (instData P) = (∑ j, |P.c j| * (P.upper j - P.lower j)).toNat := by
  unfold wL
  rw [iD_c, iD_lo, iD_hi]
  unfold vecOf
  rw [List.zip_map', List.zip_map', List.map_map, sum_localOrder]
  rfl
theorem itersL_length (N G W : ℕ) (pad : List Unit) (h : G + 1 ≤ pad.length) :
    (itersL N G W pad).length = 2 * N * ((G + 1) * (Nat.size W + 1)) := by
  unfold itersL
  rw [length_flatMap_unif _ _ ((G + 1) * (Nat.size W + 1))]
  · simp
  · intro _ _
    rw [length_flatMap_unif _ _ (Nat.size W + 1) (by simp)]
    simp; omega
theorem pows_pos (R : ℕ) : ∀ lam ∈ powsL R, 0 < lam := by
  intro lam h
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
  positivity
theorem pows_ok {K n : ℕ} (P : BoundedNFold K n) : ∀ j : ℕ,
    (∃ c, (2 : ℤ) ^ j ≤ P.upper c - P.lower c) →
      (2 : ℤ) ^ j ∈ powsL (rangeMax (vecOf P.lower) (vecOf P.upper)) := by
  rintro j ⟨c, hc⟩
  unfold powsL
  apply List.mem_map.2
  refine ⟨j, ?_, rfl⟩
  rw [List.mem_range]
  have h1 : (P.upper c - P.lower c).toNat ≤ rangeMax (vecOf P.lower) (vecOf P.upper) := by
    unfold rangeMax vecOf
    apply le_foldl_max
    rw [List.zip_map', List.map_map]
    exact List.mem_map.2 ⟨c, mem_localOrder c, rfl⟩
  have h2 : 2 ^ j ≤ (P.upper c - P.lower c).toNat := by
    have : ((2 ^ j : ℕ) : ℤ) ≤ P.upper c - P.lower c := by push_cast; exact hc
    omega
  have := Nat.lt_size.2 (le_trans h2 h1)
  omega
theorem boxNonempty_iff {K n : ℕ} (P : BoundedNFold K n) :
    boxNonempty (vecOf P.lower) (vecOf P.upper) = true ↔ ∀ j, P.lower j ≤ P.upper j := by
  unfold boxNonempty vecOf
  rw [List.zip_map', List.isEmpty_iff, List.filter_eq_nil_iff]
  constructor
  · intro h j
    have := h _ (List.mem_map.2 ⟨j, mem_localOrder j, rfl⟩)
    simpa using this
  · intro h x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
    simpa using h j
theorem natAbs_le_maxEntryL (I : Inst) (x : ℤ) (hx : x ∈ ent I) : x.natAbs ≤ maxEntryL I := by
  unfold maxEntryL
  rw [← List.foldl_map]
  exact le_foldl_max _ _ _ (List.mem_map.2 ⟨x, hx, rfl⟩)
theorem maxEntryL_le (Q : BoundedNFold k n) : maxEntryL (instData Q) ≤ maxEntry Q.blocks := by
  unfold maxEntryL
  rw [← List.foldl_map]
  apply foldl_max_le _ _ _ (Nat.zero_le _)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨i, r, c, h | h⟩ := mem_ent Q x hx <;> subst h <;> unfold maxEntry
  · exact le_trans (le_max_left _ _)
      (Finset.le_sup (f := fun p : Fin n × Fin k × Fin k =>
        max (Q.blocks.B p.1 p.2.1 p.2.2).natAbs (Q.blocks.D p.1 p.2.1 p.2.2).natAbs)
        (Finset.mem_univ (i, r, c)))
  · exact le_trans (le_max_right _ _)
      (Finset.le_sup (f := fun p : Fin n × Fin k × Fin k =>
        max (Q.blocks.B p.1 p.2.1 p.2.2).natAbs (Q.blocks.D p.1 p.2.1 p.2.2).natAbs)
        (Finset.mem_univ (i, r, c)))
theorem bounded_orig (Q : BoundedNFold k n) :
    Q.blocks.Bounded (maxEntryL (instData Q) + 1) := by
  intro i a b
  have h1 := natAbs_le_maxEntryL _ _ (B_mem_ent Q i a b)
  have h2 := natAbs_le_maxEntryL _ _ (D_mem_ent Q i a b)
  constructor
  · rw [Int.abs_eq_natAbs]; exact_mod_cast (by omega : (Q.blocks.B i a b).natAbs ≤ maxEntryL (instData Q) + 1)
  · rw [Int.abs_eq_natAbs]; exact_mod_cast (by omega : (Q.blocks.D i a b).natAbs ≤ maxEntryL (instData Q) + 1)
theorem bigBlock_bound {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (s Δ : ℤ) (hM : ∀ r c, |M r c| ≤ Δ)
    (hs : |s| ≤ Δ) (h0 : 0 ≤ Δ) (r c : Fin (3 * k)) : |bigBlock M s r c| ≤ Δ := by
  unfold bigBlock
  split_ifs <;> simp_all <;> omega
theorem bounded_aux (Q : BoundedNFold k n) (S : ℤ) :
    (auxQ Q S).blocks.Bounded (maxEntryL (instData Q) + 1) := by
  have hQ := bounded_orig Q
  intro i a b
  simp only [auxQ]
  constructor
  · split_ifs with h
    · exact bigBlock_bound _ _ _ (fun r c => (hQ _ r c).1) (by simp <;> omega) (by positivity) a b
    · exact bigBlock_bound _ _ _ (fun r c => by simp <;> omega) (by simp <;> omega) (by positivity) a b
  · split_ifs with h
    · exact bigBlock_bound _ _ _ (fun r c => (hQ _ r c).2) (by simp <;> omega) (by positivity) a b
    · exact bigBlock_bound _ _ _ (fun r c => by simp <;> omega) (by simp <;> omega) (by positivity) a b
theorem aux_g1_mono {K K' Δ Δ' : ℕ} (hK : K ≤ K') (hΔ : Δ ≤ Δ') : g1 K Δ ≤ g1 K' Δ' := by
  unfold g1
  have h1 : 2 * K * Δ + 1 ≤ 2 * K' * Δ' + 1 := by gcongr
  calc K * (2 * K * Δ + 1) ^ K ≤ K' * (2 * K' * Δ' + 1) ^ K := by gcongr
    _ ≤ K' * (2 * K' * Δ' + 1) ^ K' := by
        gcongr
        omega
theorem aux_graverBound_mono {K K' Δ Δ' : ℕ} (hK : K ≤ K') (hΔ : Δ ≤ Δ') :
    graverBound K Δ ≤ graverBound K' Δ' := by
  unfold graverBound
  have hg := aux_g1_mono hK hΔ
  have h1 : 2 * K * (K * Δ * g1 K Δ) + 1 ≤ 2 * K' * (K' * Δ' * g1 K' Δ') + 1 := by gcongr
  calc (2 * K * (K * Δ * g1 K Δ) + 1) ^ K * g1 K Δ
      ≤ (2 * K' * (K' * Δ' * g1 K' Δ') + 1) ^ K * g1 K' Δ' := by gcongr
    _ ≤ (2 * K' * (K' * Δ' * g1 K' Δ') + 1) ^ K' * g1 K' Δ' := by
        gcongr
        omega
theorem aux_dpNeed_mono {K K' Δ Δ' G G' : ℕ} (hK : K ≤ K') (hΔ : Δ ≤ Δ') (hG : G ≤ G') :
    dpNeed K Δ G ≤ dpNeed K' Δ' G' := by
  unfold dpNeed
  calc (2 * (Δ + 1) * (G + 1) + 1) ^ (K + 2) ≤ (2 * (Δ' + 1) * (G' + 1) + 1) ^ (K + 2) := by
        gcongr
    _ ≤ (2 * (Δ' + 1) * (G' + 1) + 1) ^ (K' + 2) := by
        gcongr
        omega
theorem G_le_dpNeed (K Δ G : ℕ) : G + 1 ≤ dpNeed K Δ G := by
  unfold dpNeed
  have h1 : G + 1 ≤ 2 * (Δ + 1) * (G + 1) + 1 := by nlinarith
  exact le_trans h1 (Nat.le_self_pow (by omega) _)
end params
theorem solve_correct' (bs : BS) (hbs : BSSpec bs) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (Q : BoundedNFold k n) (pad : List Unit)
    (hpad : dpNeed (3 * k) (maxEntry Q.blocks + 1) (graverBound (3 * k) (maxEntry Q.blocks + 1))
      ≤ pad.length) :
    ∃ a : Answer (LocalCol k n), CorrectAnswer Q.program a ∧ a ≠ Answer.unbounded ∧
      encAnsL (solveL bs (instData Q) pad) = encAnswer (localOrder k n) a := by
  have hme := maxEntryL_le Q
  have hG : gOf (instData Q) = graverBound (3 * k) (maxEntryL (instData Q) + 1) := by
    simp only [gOf, iD_Kc]
  have hpad1 : dpNeed (3 * k) (maxEntryL (instData Q) + 1) (gOf (instData Q)) ≤ pad.length := by
    rw [hG]
    exact le_trans (aux_dpNeed_mono le_rfl (by omega) (aux_graverBound_mono le_rfl (by omega))) hpad
  have hpadG : gOf (instData Q) + 1 ≤ pad.length := le_trans (G_le_dpNeed _ _ _) hpad1
  by_cases hbox : boxNonempty (instData Q).lo (instData Q).hi = true
  · have hbox' : ∀ j, Q.lower j ≤ Q.upper j := (boxNonempty_iff Q).1 hbox
    obtain ⟨za, hza, hopt⟩ := loop_correct bs hbs (auxQ Q (slackBound (instData Q)))
      (Δ := maxEntryL (instData Q) + 1) (bounded_aux Q _) (gOf (instData Q)) (le_of_eq hG.symm)
      pad hpad1
      (powsL (rangeMax (instData (auxQ Q (slackBound (instData Q)))).lo
        (instData (auxQ Q (slackBound (instData Q)))).hi)) (pows_pos _) (pows_ok _)
      (itersL (3 * (instData Q).Kc * ((instData Q).nc + 1)) (gOf (instData Q))
        (wL (instData (auxQ Q (slackBound (instData Q))))) pad)
      (by rw [itersL_length _ _ _ _ hpadG, wL_instData, iD_Kc, iD_nc]; apply le_of_eq; ring)
      (za0 Q) (za0_feasible Q hbox')
    have hobj : dotL (instData (auxQ Q (slackBound (instData Q)))).c (vecOf za) =
        Objective (auxQ Q (slackBound (instData Q))).program za := by
      rw [iD_c, dotL_vecOf]; rfl
    by_cases h0 : Objective (auxQ Q (slackBound (instData Q))).program za = 0
    · have hfeas := projz_feasible Q _ za hopt.1 (aux_obj_zero Q _ za hopt.1 h0)
      obtain ⟨z, hz, hzopt⟩ := loop_correct bs hbs Q (Δ := maxEntryL (instData Q) + 1)
        (bounded_orig Q) (gOf (instData Q))
        (by rw [hG]; exact aux_graverBound_mono (by omega) le_rfl) pad
        (le_trans (aux_dpNeed_mono (by omega) le_rfl le_rfl) hpad1)
        (powsL (rangeMax (instData Q).lo (instData Q).hi)) (pows_pos _) (pows_ok _)
        (itersL ((instData Q).Kc * (instData Q).nc) (gOf (instData Q)) (wL (instData Q)) pad)
        (by rw [itersL_length _ _ _ _ hpadG, wL_instData, iD_Kc, iD_nc]; apply le_of_eq; ring)
        (projz za) hfeas
      refine ⟨Answer.optimum z (Objective Q.program z), ⟨hzopt, rfl⟩, by simp, ?_⟩
      unfold solveL
      rw [if_pos hbox]
      dsimp only
      have hp : projL (instData Q).Kc (instData Q).nc (vecOf za) = vecOf (projz za) := by
        rw [iD_Kc, iD_nc]; exact projL_eq hk za
      rw [auxInst_eq, auxStart_eq, hza, hobj, if_pos h0, hp, hz]
      simp only [encAnsL, encAnswer, encVector, if_true]
      rw [iD_c, dotL_vecOf]
      rfl
    · refine ⟨Answer.infeasible, ?_, by simp, ?_⟩
      · rintro ⟨y, hy⟩
        have h1 := hopt.2 (zlift y) (zlift_feasible Q _ (slack_nonneg Q) y hy)
        rw [zlift_obj] at h1
        have h2 := aux_obj_nonneg Q _ za hopt.1
        exact h0 (le_antisymm h1 h2)
      · unfold solveL
        rw [if_pos hbox]
        dsimp only
        rw [auxInst_eq, auxStart_eq, hza, hobj, if_neg h0]
        rfl
  · refine ⟨Answer.infeasible, ?_, by simp, ?_⟩
    · rintro ⟨y, hy⟩
      apply hbox
      rw [iD_lo, iD_hi, boxNonempty_iff]
      intro j
      have := ((feasible_iff Q y).1 hy).2 j
      exact le_trans this.1 this.2
    · unfold solveL
      rw [if_neg hbox]
      rfl
end FourBlockIP350.NF.AUX

open FourBlockIP350.Main FourBlockIP350.NF OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic in
theorem solution (bs : BS) (hbs : BSSpec bs) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (Q : BoundedNFold k n) (pad : List Unit)
    (hpad : dpNeed (3 * k) (maxEntry Q.blocks + 1) (graverBound (3 * k) (maxEntry Q.blocks + 1))
      ≤ pad.length) :
    ∃ a : Answer (LocalCol k n), CorrectAnswer Q.program a ∧ a ≠ Answer.unbounded ∧
      encAnsL (solveL bs (instData Q) pad) = encAnswer (localOrder k n) a := by
  apply FourBlockIP350.NF.AUX.solve_correct' <;> assumption
