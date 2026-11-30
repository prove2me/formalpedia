-- Prove2me | solution 1 for APSCounting893.Main.uniform_initial_tuple_enumeration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T02:08:46.712135+00:00
-- url     : https://prove2.me/submissions/3c1119d6-4797-4d77-9531-00150391bd98

import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Theorems.hex_23.hex_62.Thm_APSCounting893_Main_uniform_resultant_degree_metadata
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma uniform_initial_tuple_enumeration_proof (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ (count bound : Word → ℕ) (digit root : Word × (ℕ × ℕ) → ℕ),
      ComputableTidilyInPolyTime count encBits encNat ∧
      ComputableTidilyInPolyTime bound encBits encNat ∧
      ComputableTidilyInPolyTime digit (encPair encBits (encPair encNat encNat)) encNat ∧
      ComputableTidilyInPolyTime root (encPair encBits (encPair encNat encNat)) encNat ∧
      (∀ (x : Word) (t i : ℕ),root (x,(t,i)) ≤ bound x) ∧
      ∀ x,n x ≤ x.length →
        count x=(∏ i : Fin (n x),degree (x,i.val)) ∧
        bound x=(∑ i : Fin (n x),degree (x,i.val)) ∧
        ∀ (t : Fin (∏ k : Fin (n x),degree (x,k.val))) (i : Fin (n x)),
          let c:=(finPiFinEquiv (n:=fun k : Fin (n x)=>degree (x,k.val))).symm t
          digit (x,(t.val,i.val))=(c i).val ∧
          root (x,(t.val,i.val))=(∑ k : Fin i.val,degree (x,k.val))+(c i).val+1 := by
  obtain ⟨P,S,M,hP,hS,hM,hCorrect,hMCorrect⟩:=uniform_resultant_degree_metadata n degree hn hd
  let count : Word → ℕ:=fun x=>P (x,n x)
  let bound : Word → ℕ:=fun x=>S (x,n x)
  let digit : Word × (ℕ × ℕ) → ℕ:=fun q=>q.2.1/P (q.1,q.2.2)%degree (q.1,q.2.2)
  let rawRoot : Word × (ℕ × ℕ) → ℕ:=fun q=>S (q.1,q.2.2)+digit q+1
  let root : Word × (ℕ × ℕ) → ℕ:=fun q=>min (rawRoot q) (bound q.1)
  have hCount : ComputableTidilyInPolyTime count encBits encNat:=hP.comp ((id' (encIn:=encBits)).prod hn)
  have hBound : ComputableTidilyInPolyTime bound encBits encNat:=hS.comp ((id' (encIn:=encBits)).prod hn)
  have hx:=fst encBits (encPair encNat encNat)
  have ht:=(snd encBits (encPair encNat encNat)).fst'
  have hi:=(snd encBits (encPair encNat encNat)).snd'
  have hDigit : ComputableTidilyInPolyTime digit (encPair encBits (encPair encNat encNat)) encNat :=
    binary_mod' (binary_div' ht (hP.comp (hx.prod hi))) (hd.comp (hx.prod hi))
  have hRaw : ComputableTidilyInPolyTime rawRoot (encPair encBits (encPair encNat encNat)) encNat :=
    binary_add' (binary_add' (hS.comp (hx.prod hi)) hDigit) (const 1)
  have hRoot : ComputableTidilyInPolyTime root (encPair encBits (encPair encNat encNat)) encNat := by
    apply (ite_decide (binary_le' hRaw (hBound.comp hx)) hRaw (hBound.comp hx)).of_enc_eq
    intro q
    by_cases hq : rawRoot q ≤ bound q.1
    · simp only [root,Function.comp_apply,hq,ite_true,min_eq_left hq]
    · simp only [root,Function.comp_apply,hq,ite_false,min_eq_right (by omega : bound q.1 ≤ rawRoot q)]
  refine ⟨count,bound,digit,root,hCount,hBound,hDigit,hRoot,?_,?_⟩
  · intro x t i
    exact Nat.min_le_right _ _
  · intro x hLength
    have hCountValue : count x=∏ i : Fin (n x),degree (x,i.val):=(hCorrect x (n x) hLength).1
    have hBoundValue : bound x=∑ i : Fin (n x),degree (x,i.val):=(hCorrect x (n x) hLength).2
    refine ⟨hCountValue,hBoundValue,?_⟩
    intro t i
    let c:=(finPiFinEquiv (n:=fun k : Fin (n x)=>degree (x,k.val))).symm t
    have hPrefixLength : i.val ≤ x.length := (Nat.le_of_lt i.isLt).trans hLength
    have hDigitValue : digit (x,(t.val,i.val))=(c i).val := by
      change t.val/P (x,i.val)%degree (x,i.val)=(c i).val
      rw [(hCorrect x i.val hPrefixLength).1]
      rfl
    have hRawValue : rawRoot (x,(t.val,i.val))=
        (∑ k : Fin i.val,degree (x,k.val))+(c i).val+1 := by
      change S (x,i.val)+digit (x,(t.val,i.val))+1=_
      rw [(hCorrect x i.val hPrefixLength).2,hDigitValue]
    have hPrefixSum :
        (∑ k : Fin i.val,degree (x,k.val))+degree (x,i.val) ≤
          ∑ k : Fin (n x),degree (x,k.val) := by
      have hRanges : (∑ k∈Finset.range (i.val+1),degree (x,k)) ≤
          ∑ k∈Finset.range (n x),degree (x,k) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt))
      rw [Finset.sum_range_succ,←Fin.sum_univ_eq_sum_range (fun k=>degree (x,k)) i.val,
        ←Fin.sum_univ_eq_sum_range (fun k=>degree (x,k)) (n x)] at hRanges
      exact hRanges
    have hRawBound : rawRoot (x,(t.val,i.val)) ≤ bound x := by
      rw [hRawValue,hBoundValue]
      have hDigitBound:=(c i).isLt
      omega
    refine ⟨hDigitValue,?_⟩
    change min (rawRoot (x,(t.val,i.val))) (bound x)=_
    rw [min_eq_left hRawBound,hRawValue]
end APSCounting893.Main
end Component_0

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ (count bound : Word → ℕ) (digit root : Word × (ℕ × ℕ) → ℕ),
      ComputableTidilyInPolyTime count encBits encNat ∧
      ComputableTidilyInPolyTime bound encBits encNat ∧
      ComputableTidilyInPolyTime digit (encPair encBits (encPair encNat encNat)) encNat ∧
      ComputableTidilyInPolyTime root (encPair encBits (encPair encNat encNat)) encNat ∧
      (∀ (x : Word) (t i : ℕ),root (x,(t,i)) ≤ bound x) ∧
      ∀ x,n x ≤ x.length →
        count x=(∏ i : Fin (n x),degree (x,i.val)) ∧
        bound x=(∑ i : Fin (n x),degree (x,i.val)) ∧
        ∀ (t : Fin (∏ k : Fin (n x),degree (x,k.val))) (i : Fin (n x)),
          let c:=(finPiFinEquiv (n:=fun k : Fin (n x)=>degree (x,k.val))).symm t
          digit (x,(t.val,i.val))=(c i).val ∧
          root (x,(t.val,i.val))=(∑ k : Fin i.val,degree (x,k.val))+(c i).val+1 := by
  exact uniform_initial_tuple_enumeration_proof n degree hn hd
