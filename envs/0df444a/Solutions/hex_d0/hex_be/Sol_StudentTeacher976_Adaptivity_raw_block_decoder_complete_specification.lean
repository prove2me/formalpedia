-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.raw_block_decoder_complete_specification
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T06:55:32.548729+00:00
-- url     : https://prove2.me/submissions/52748370-1abc-4fdd-914b-07aafdf03d53

import Definitions.hex_f7.hex_bc.Def_StudentTeacher976_Adaptivity_InputConversion

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NormalizationData
open QAdvFew.PoQOracle
 theorem chunk_flatMap {α : Type} (X : List α) (fallback : α) (f : α → Word) (d j : ℕ) (hj : j < X.length)
     (hlen : ∀ a ∈ X, (f a).length = d) :
     ((X.flatMap f).drop (j*d)).take d = f (X.getD j fallback) := by
   induction X generalizing j with
   | nil => simp at hj
   | cons a X ih =>
     have ha := hlen a List.mem_cons_self
     cases j with
     | zero => simpa [ha] using (show ((f a ++ X.flatMap f).take (f a).length) = f a by simp)
     | succ j =>
       have hh := ih j (by simpa using hj) (fun b hb => hlen b (List.mem_cons_of_mem a hb))
       have he : (f a).drop (j*d+d) = [] := List.drop_eq_nil_iff.mpr (by omega)
       simpa [List.flatMap_cons,Nat.succ_mul,List.drop_append,ha,Nat.add_sub_cancel,he] using hh


end StudentTeacher976.Adaptivity.NormalizationData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.RawTupleData
open QAdvFew.PoQOracle
 def rawInput (X : List Word) : Word := X.flatten
 theorem rawInput_length (n k : ℕ) (X : List Word) (hX : TupleShape n k X) :
     (rawInput X).length=n*k := by
   have h : (X.map List.length).sum = X.length*n := by
     calc
       (X.map List.length).sum = (X.map fun _ => n).sum := by
         congr 1
         exact List.map_congr_left (fun a ha => hX.2 a ha)
       _ = X.length*n := by simp
   simpa [rawInput,List.length_flatten,hX.1,Nat.mul_comm] using h

 theorem decodeBlocks_rawInput (n k : ℕ) (X : List Word) (hX : TupleShape n k X) :
     decodeBlocks n k (rawInput X)=X := by
   apply List.ext_getElem (by simp [decodeBlocks,hX.1])
   intro j hj hjX
   simp only [decodeBlocks,List.getElem_map,List.getElem_range]
   have h := NormalizationData.chunk_flatMap X [] id n j hjX hX.2
   simpa only [rawInput,List.flatMap_id,List.getD_eq_getElem _ _ hjX,id_eq] using h

 theorem blockInput_rawInput (r : ℕ → ℕ) (n k : ℕ) (hn : 0<n) (hk : 0<k)
     (hfixed : k=resource r (n*k)) (X : List Word) (hX : TupleShape n k X) :
     blockInput r (rawInput X)=some X := by
   have hlen := rawInput_length n k X hX
   have hmod : n*k%k=0 := Nat.mul_mod_left n k
   have hdiv : n*k/k=n := Nat.mul_div_cancel n hk
   simp only [blockInput,hlen,← hfixed]
   rw [if_pos ⟨Nat.mul_pos hn hk,hk,hmod⟩,hdiv,decodeBlocks_rawInput n k X hX]


end StudentTeacher976.Adaptivity.RawTupleData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.RawBlockSemantics
open QAdvFew.PoQOracle

private theorem decode_flatten (n k : ℕ) (x : Word) :
    (decodeBlocks n k x).flatten=x.take (n*k) := by
  induction k with
  | zero => simp [decodeBlocks]
  | succ k ih =>
    rw [decodeBlocks,List.range_succ,List.map_append,List.map_singleton,List.flatten_append]
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    change (decodeBlocks n k x).flatten ++ (x.drop (k*n)).take n=x.take (n*(k+1))
    rw [ih,Nat.mul_succ,List.take_add]
    simp only [Nat.mul_comm]

private theorem block_flatten (r : ℕ→ℕ) (x : Word) (X : List Word)
    (h : blockInput r x=some X) : X.flatten=x := by
  unfold blockInput at h
  dsimp only at h
  split at h
  · rename_i hp
    simp only [Option.some.injEq] at h
    subst X
    rw [decode_flatten,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hp.2.2),List.take_length]
  · simp at h

private theorem block_shape (r : ℕ → ℕ) (x : Word) (X : List Word)
    (h : blockInput r x = some X) :
    TupleShape (x.length / resource r x.length) (resource r x.length) X ∧
      0 < resource r x.length ∧ resource r x.length ≤ x.length := by
  unfold blockInput at h
  dsimp only at h
  split at h
  · rename_i hp
    simp only [Option.some.injEq] at h
    subst X
    obtain ⟨hm, hk, hmod⟩ := hp
    have hmul : x.length / resource r x.length * resource r x.length = x.length :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
    refine ⟨⟨by simp [decodeBlocks], ?_⟩, hk,
      Nat.le_of_dvd hm (Nat.dvd_of_mod_eq_zero hmod)⟩
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    have hjlt := List.mem_range.mp hj
    have hbound := Nat.mul_le_mul_left (x.length / resource r x.length) (Nat.succ_le_of_lt hjlt)
    rw [hmul, Nat.mul_succ, Nat.mul_comm (x.length / resource r x.length) j] at hbound
    simp only [List.length_take, List.length_drop]
    rw [Nat.min_eq_left]
    omega
  · simp at h



theorem specification (r : ℕ→ℕ) :
    (∀n k : ℕ,0<n → 0<k → k=resource r (n*k) →
      ∀X : List Word,TupleShape n k X → X.flatten.length=n*k ∧ blockInput r X.flatten=some X) ∧
    (∀x : Word,∀X : List Word,blockInput r x=some X →
      0<x.length/resource r x.length ∧ 0<resource r x.length ∧
      TupleShape (x.length/resource r x.length) (resource r x.length) X ∧ X.flatten=x) ∧
    ∀n k : ℕ,0<n → 0<k → k=resource r (n*k) →
      ∀x : Word,x.length=n*k → ∃!X : List Word,
        TupleShape n k X ∧ blockInput r x=some X ∧ X.flatten=x := by
  refine ⟨?_,?_,?_⟩
  · intro n k hn hk he X hX
    exact ⟨RawTupleData.rawInput_length n k X hX,
      RawTupleData.blockInput_rawInput r n k hn hk he X hX⟩
  · intro x X h
    have hs := block_shape r x X h
    exact ⟨Nat.div_pos hs.2.2 hs.2.1,hs.2.1,hs.1,block_flatten r x X h⟩
  · intro n k hn hk he x hlen
    have hcount : resource r x.length=k := by rw [hlen,←he]
    have hdiv : x.length/k=n := by rw [hlen];exact Nat.mul_div_cancel n hk
    have hp : blockInput r x=some (decodeBlocks n k x) := by
      unfold blockInput
      dsimp only
      rw [hcount,if_pos ⟨by rw [hlen];exact Nat.mul_pos hn hk,hk,
        by rw [hlen];exact Nat.mul_mod_left n k⟩,hdiv]
    have hs := block_shape r x (decodeBlocks n k x) hp
    have hshape : TupleShape n k (decodeBlocks n k x) := by
      simpa only [hcount,hdiv] using hs.1
    refine ⟨decodeBlocks n k x,⟨hshape,hp,block_flatten r x _ hp⟩,?_⟩
    intro Y hY
    exact Option.some.inj (hY.2.1.symm.trans hp)
end StudentTeacher976.Adaptivity.RawBlockSemantics
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (r : ℕ→ℕ) :
    (∀n k : ℕ,0<n → 0<k → k=resource r (n*k) →
      ∀X : List Word,TupleShape n k X → X.flatten.length=n*k ∧ blockInput r X.flatten=some X) ∧
    (∀x : Word,∀X : List Word,blockInput r x=some X →
      0<x.length/resource r x.length ∧ 0<resource r x.length ∧
      TupleShape (x.length/resource r x.length) (resource r x.length) X ∧ X.flatten=x) ∧
    ∀n k : ℕ,0<n → 0<k → k=resource r (n*k) →
      ∀x : Word,x.length=n*k → ∃!X : List Word,
        TupleShape n k X ∧ blockInput r x=some X ∧ X.flatten=x := RawBlockSemantics.specification r
end
