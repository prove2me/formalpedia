-- Prove2me | solution 1 for APSCounting893.Main.native_finite_homotopy_metadata
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T03:16:01.432143+00:00
-- url     : https://prove2.me/submissions/dafb05b6-723e-465d-8a98-4f3d5744b170

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Theorems.hex_23.hex_62.Thm_APSCounting893_Main_uniform_resultant_degree_metadata
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_binaryListProduct :
    ComputableTidilyInPolyTime (List.prod : List ℕ → ℕ) (encList encNat) encNat := by
  have hq:=fst (encPair (encList encNat) encNat) encNat
  have h:=foldlWith_of_bounded_growth (encA:=encNat) (encL:=encList encNat)
    (encB:=encNat) (par:=fun l : List ℕ=>l) (list:=fun l=>l)
    (step:=fun _ s a=>s*a) id' id' (const 1)
    (binary_mul.comp (hq.snd'.prod (snd _ _)))
    (growth:=fun l=>(encList encNat l).length+1) (.add .self (.const 1))
    (fun l s a ha=>by
      have hh:=length_le_encList_of_mem encNat ha
      simp only [encNat_apply,Nat.size_eq_bits_len] at hh ⊢
      have hm:=Nat.size_mul_le s a
      omega)
  simpa only [←List.prod_eq_foldl] using h
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def boundedBinarySum (n : Word → ℕ) (term : Word × ℕ → ℕ) (x : Word) : ℕ :=
  ((List.range (min (n x) x.length)).map (fun i=>term (x,i))).sum
lemma native_bounded_sum_range :
    ComputableTidilyInPolyTime List.range encUnary (encList encNat) := by
  have h:=(map unary_to_binary).comp range
  apply h.of_enc_eq
  intro n
  congr 1
  exact (List.map_id (List.range n)).symm
lemma native_boundedBinarySum (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (ht : ComputableTidilyInPolyTime term (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (boundedBinarySum n term) encBits encNat := by
  have hLength:=unary_to_binary.comp length_bits
  have hClamp : ComputableTidilyInPolyTime (fun x=>min (n x) x.length) encBits encNat := by
    apply (ite_decide (binary_le' hn hLength) hn hLength).of_enc_eq
    intro x
    by_cases hx : n x ≤ x.length
    · simp only [Function.comp_apply,hx,ite_true,min_eq_left hx]
    · simp only [Function.comp_apply,hx,ite_false,min_eq_right (by omega : x.length ≤ n x)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun x=>Nat.min_le_right _ _)
  exact binary_sum.comp (mapWithInput (native_bounded_sum_range.comp hUnary) ht)
lemma boundedBinarySum_of_le (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) :
    boundedBinarySum n term x=∑ i : Fin (n x),term (x,i.val) := by
  unfold boundedBinarySum
  rw [min_eq_left hn]
  have h (m : ℕ) : ((List.range m).map (fun i=>term (x,i))).sum=
      ∑ i∈Finset.range m,term (x,i) := by
    induction m with
    | zero=>simp
    | succ m hm=>
      simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_cons,
        List.sum_nil,add_zero,Finset.sum_range_succ,hm]
  rw [h]
  exact (Fin.sum_univ_eq_sum_range (fun i=>term (x,i)) (n x)).symm
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def boundedBinaryProduct (n : Word → ℕ) (term : Word × ℕ → ℕ) (x : Word) : ℕ :=
  ((List.range (min (n x) x.length)).map (fun i=>term (x,i))).prod
lemma native_boundedBinaryProduct (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (ht : ComputableTidilyInPolyTime term (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (boundedBinaryProduct n term) encBits encNat := by
  have hLength:=unary_to_binary.comp length_bits
  have hClamp : ComputableTidilyInPolyTime (fun x=>min (n x) x.length) encBits encNat := by
    apply (ite_decide (binary_le' hn hLength) hn hLength).of_enc_eq
    intro x
    by_cases hx : n x ≤ x.length
    · simp only [Function.comp_apply,hx,ite_true,min_eq_left hx]
    · simp only [Function.comp_apply,hx,ite_false,min_eq_right (by omega : x.length ≤ n x)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun x=>Nat.min_le_right _ _)
  exact native_binaryListProduct.comp (mapWithInput (native_bounded_sum_range.comp hUnary) ht)
lemma list_range_map_prod_fin (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).prod=∏ i : Fin n,f i.val := by
  rw [Fin.prod_univ_eq_prod_range]
  induction n with
  | zero=>simp
  | succ n hn=>
    simp only [List.range_succ,List.map_append,List.map_singleton,List.prod_append,List.prod_cons,
      List.prod_nil,mul_one,Finset.prod_range_succ,hn]
lemma boundedBinaryProduct_of_le (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) :
    boundedBinaryProduct n term x=∏ i : Fin (n x),term (x,i.val) := by
  unfold boundedBinaryProduct
  rw [min_eq_left hn,list_range_map_prod_fin]
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def finiteHomotopyMetadataWord (q : Word × ℕ) : Word:=frame q.1++q.2.bits
lemma native_finiteHomotopyMetadataWord :
    ComputableTidilyInPolyTime finiteHomotopyMetadataWord (encPair encBits encNat) encBits :=
  bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
def finiteHomotopySuffixProduct (N : Word → ℕ) (degree : Word × ℕ → ℕ) (q : Word × ℕ) : ℕ:=
  boundedBinaryProduct (fun w=>N (unframe w)+1-(ofBits (dropFrame w)+2))
    (fun p=>degree (unframe p.1,ofBits (dropFrame p.1)+2+p.2))
    (finiteHomotopyMetadataWord q)
lemma native_finiteHomotopySuffixProduct (N : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (finiteHomotopySuffixProduct N degree) (encPair encBits encNat) encNat := by
  have hDecoded:=bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hLength:=binary_sub' (binary_add' (hN.comp ComputableTidilyInPolyTime.unframe) (const 1))
    (binary_add' hDecoded (const 2))
  have hx:=fst encBits encNat
  have hShift:=binary_add' (hDecoded.comp hx) (const 2)
  have hTerm:=hDegree.comp ((ComputableTidilyInPolyTime.unframe.comp hx).prod
    (binary_add' hShift (snd encBits encNat)))
  exact (native_boundedBinaryProduct _ _ hLength hTerm).comp native_finiteHomotopyMetadataWord
lemma finiteHomotopySuffixProduct_correct (N : Word → ℕ) (degree : Word × ℕ → ℕ)
    (x : Word) (j : ℕ) (hLength : N x+1 ≤ x.length) :
    finiteHomotopySuffixProduct N degree (x,j)=
      ∏ k∈Finset.Ico (j+2) (N x+1),degree (x,k) := by
  have hBound : N x+1-(j+2) ≤ (frame x++j.bits).length := by
    simp only [List.length_append,length_frame]
    omega
  simp only [finiteHomotopySuffixProduct,boundedBinaryProduct,finiteHomotopyMetadataWord,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  rw [min_eq_left hBound,list_range_map_prod_fin]
  change (∏ i : Fin (N x+1-(j+2)),degree (x,j+2+i.val))=_
  rw [Fin.prod_univ_eq_prod_range (fun k=>degree (x,j+2+k)) (N x+1-(j+2)),
    Finset.prod_Ico_eq_prod_range]
lemma native_finite_homotopy_metadata_proof
    (N K : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hK : ComputableTidilyInPolyTime K encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ (count suffix : Word × ℕ → ℕ) (base D E : Word → ℕ),
      ComputableTidilyInPolyTime count (encPair encBits encNat) encNat ∧
      ComputableTidilyInPolyTime suffix (encPair encBits encNat) encNat ∧
      ComputableTidilyInPolyTime base encBits encNat ∧
      ComputableTidilyInPolyTime D encBits encNat ∧
      ComputableTidilyInPolyTime E encBits encNat ∧
      (∀ x,E x=D x+N x*((D x)^2*K x)) ∧
      ∀ x,N x+1 ≤ x.length →
        D x=(∏ i : Fin (N x+1),degree (x,i.val)) ∧
        base x=(∏ k∈Finset.range (N x),degree (x,k+1)) ∧
        (∀ j,j < N x → count (x,j)=(∏ i : Fin (j+1),degree (x,i.val))) ∧
        ∀ j,suffix (x,j)=∏ k∈Finset.Ico (j+2) (N x+1),degree (x,k) := by
  have hn:=binary_add' hN (const 1)
  obtain ⟨P,S,M,hP,hS,hM,hPrefixes,hResultant⟩:=
    uniform_resultant_degree_metadata (fun x=>N x+1) degree hn hDegree
  let count : Word × ℕ → ℕ:=fun q=>P (q.1,q.2+1)
  let suffix:=finiteHomotopySuffixProduct N degree
  let base : Word → ℕ:=boundedBinaryProduct N (fun q=>degree (q.1,q.2+1))
  let D : Word → ℕ:=fun x=>P (x,N x+1)
  let E : Word → ℕ:=fun x=>D x+N x*(D x*D x*K x)
  have hCount : ComputableTidilyInPolyTime count (encPair encBits encNat) encNat :=
    hP.comp ((fst encBits encNat).prod (binary_add' (snd encBits encNat) (const 1)))
  have hSuffix:=native_finiteHomotopySuffixProduct N degree hN hDegree
  have hBase : ComputableTidilyInPolyTime base encBits encNat :=
    native_boundedBinaryProduct _ _ hN
      (hDegree.comp ((fst encBits encNat).prod (binary_add' (snd encBits encNat) (const 1))))
  have hD : ComputableTidilyInPolyTime D encBits encNat :=
    hP.comp ((id' (encIn:=encBits)).prod hn)
  have hE : ComputableTidilyInPolyTime E encBits encNat :=
    binary_add' hD (binary_mul' hN (binary_mul' (binary_mul' hD hD) hK))
  refine ⟨count,suffix,base,D,E,hCount,hSuffix,hBase,hD,hE,?_,?_⟩
  · intro x
    simp only [E,pow_two]
  · intro x hLength
    refine ⟨(hPrefixes x (N x+1) hLength).1,?_,?_,?_⟩
    · change boundedBinaryProduct N (fun q=>degree (q.1,q.2+1)) x=_
      rw [boundedBinaryProduct_of_le _ _ x (by omega)]
      change (∏ i : Fin (N x),degree (x,i.val+1))=_
      exact Fin.prod_univ_eq_prod_range (fun k=>degree (x,k+1)) (N x)
    · intro j hj
      exact (hPrefixes x (j+1) (by omega)).1
    · intro j
      exact finiteHomotopySuffixProduct_correct N degree x j hLength
end APSCounting893.Main
end Component_3

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (N K : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hK : ComputableTidilyInPolyTime K encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ (count suffix : Word × ℕ → ℕ) (base D E : Word → ℕ),
      ComputableTidilyInPolyTime count (encPair encBits encNat) encNat ∧
      ComputableTidilyInPolyTime suffix (encPair encBits encNat) encNat ∧
      ComputableTidilyInPolyTime base encBits encNat ∧
      ComputableTidilyInPolyTime D encBits encNat ∧
      ComputableTidilyInPolyTime E encBits encNat ∧
      (∀ x,E x=D x+N x*((D x)^2*K x)) ∧
      ∀ x,N x+1 ≤ x.length →
        D x=(∏ i : Fin (N x+1),degree (x,i.val)) ∧
        base x=(∏ k∈Finset.range (N x),degree (x,k+1)) ∧
        (∀ j,j < N x → count (x,j)=(∏ i : Fin (j+1),degree (x,i.val))) ∧
        ∀ j,suffix (x,j)=∏ k∈Finset.Ico (j+2) (N x+1),degree (x,k) := by
  exact native_finite_homotopy_metadata_proof N K degree hN hK hDegree
