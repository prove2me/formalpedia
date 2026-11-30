-- Prove2me | solution 1 for APSCounting893.Main.native_homogeneous_prefix_address
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T04:07:59.177286+00:00
-- url     : https://prove2.me/submissions/b46c1ab8-c18d-499f-95f9-9572839051c9

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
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
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def boundedKroneckerPower (q : Word × (ℕ × ℕ)) : ℕ := q.2.1^(min q.2.2 q.1.length)
lemma native_boundedKroneckerPower :
    ComputableTidilyInPolyTime boundedKroneckerPower (encPair encBits (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encBits (encPair encNat encNat))
  have hlen := length_bits.comp hi.fst'
  have hindex := hi.snd'.snd'
  have hlength := unary_to_binary.comp hlen
  have hclamp := ite_decide (binary_le' hindex hlength) hindex hlength
  have hclamp' : ComputableTidilyInPolyTime (fun q : Word × (ℕ × ℕ)=>min q.2.2 q.1.length)
      (encPair encBits (encPair encNat encNat)) encNat := by
    apply hclamp.of_enc_eq
    intro q
    by_cases hq : q.2.2 ≤ q.1.length
    · simp only [Function.comp_apply,hq,ite_true,min_eq_left hq]
    · simp only [Function.comp_apply,hq,ite_false,min_eq_right (by omega : q.1.length ≤ q.2.2)]
  have he := binary_to_unary_bounded hclamp' hlen (fun q=>Nat.min_le_right _ _)
  exact (binary_pow' hi.snd'.fst' he).of_enc_eq (fun _=>rfl)
lemma boundedKroneckerPower_of_le (x : Word) (B i : ℕ) (hi : i ≤ x.length) :
    boundedKroneckerPower (x,(B,i))=B^i := by simp only [boundedKroneckerPower,min_eq_left hi]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def prefixAddressDigit (d t : Word → ℕ) (q : Word × ℕ) : ℕ:=
  t q.1/boundedKroneckerPower (q.1,(d q.1+2,q.2))%(d q.1+2)
def prefixAddressWeight (s d t : Word → ℕ) : Word → ℕ:=
  boundedBinarySum s (prefixAddressDigit d t)
def prefixAddressEntry (s d r t : Word → ℕ) (q : Word × ℕ) : ℕ:=
  if q.2 < s q.1 then prefixAddressDigit d t q else
    if q.2=s q.1 then r q.1-prefixAddressWeight s d t q.1 else 0
def homogeneousPrefixAddress (N s d r t : Word → ℕ) : Word → ℕ:=
  boundedBinarySum (fun x=>N x+1) (fun q=>prefixAddressEntry s d r t q*
    boundedKroneckerPower (q.1,(d q.1+2,q.2)))

lemma native_prefixAddressDigit (d t : Word → ℕ)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (ht : ComputableTidilyInPolyTime t encBits encNat) :
    ComputableTidilyInPolyTime (prefixAddressDigit d t) (encPair encBits encNat) encNat := by
  have hx:=fst encBits encNat
  have hB:=binary_add' (hd.comp hx) (const 2)
  exact binary_mod' (binary_div' (ht.comp hx)
    (native_boundedKroneckerPower.comp (hx.prod (hB.prod (snd encBits encNat))))) hB

lemma native_homogeneousPrefixAddress (N s d r t : Word → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hs : ComputableTidilyInPolyTime s encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hr : ComputableTidilyInPolyTime r encBits encNat)
    (ht : ComputableTidilyInPolyTime t encBits encNat) :
    ComputableTidilyInPolyTime (homogeneousPrefixAddress N s d r t) encBits encNat := by
  have hDigit:=native_prefixAddressDigit d t hd ht
  have hWeight:=native_boundedBinarySum s (prefixAddressDigit d t) hs hDigit
  have hx:=fst encBits encNat
  have hi:=snd encBits encNat
  have hEntry : ComputableTidilyInPolyTime (prefixAddressEntry s d r t)
      (encPair encBits encNat) encNat:=
    ite_decide (binary_lt' hi (hs.comp hx)) hDigit
      (ite_decide (decide_eq' hi (hs.comp hx)) (binary_sub' (hr.comp hx) (hWeight.comp hx)) (const 0))
  have hPower:=native_boundedKroneckerPower.comp
    (hx.prod ((binary_add' (hd.comp hx) (const 2)).prod hi))
  exact native_boundedBinarySum _ _ (binary_add' hN (const 1)) (binary_mul' hEntry hPower)

lemma native_homogeneous_prefix_address_proof (N s d r t : Word → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hs : ComputableTidilyInPolyTime s encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hr : ComputableTidilyInPolyTime r encBits encNat)
    (ht : ComputableTidilyInPolyTime t encBits encNat) :
    ∃ address : Word → ℕ,ComputableTidilyInPolyTime address encBits encNat ∧
      ∀ x,N x+1 ≤ x.length → s x ≤ N x → r x ≤ d x →
        address x < (d x+2)^(N x+1) ∧
        ∀ i : Fin (N x+1),
          address x/(d x+2)^i.val%(d x+2)=
            if i.val < s x then t x/(d x+2)^i.val%(d x+2) else
              if i.val=s x then r x-(∑ k : Fin (s x),t x/(d x+2)^k.val%(d x+2)) else 0 := by
  refine ⟨homogeneousPrefixAddress N s d r t,
    native_homogeneousPrefixAddress N s d r t hN hs hd hr ht,?_⟩
  intro x hLength hStage hDegree
  have hDigit (i : ℕ) (hi : i ≤ x.length) :
      prefixAddressDigit d t (x,i)=t x/(d x+2)^i%(d x+2) := by
    simp only [prefixAddressDigit,boundedKroneckerPower_of_le x (d x+2) i hi]
  have hWeight : prefixAddressWeight s d t x=
      ∑ k : Fin (s x),t x/(d x+2)^k.val%(d x+2) := by
    rw [prefixAddressWeight,boundedBinarySum_of_le _ _ x (by omega)]
    apply Finset.sum_congr rfl
    intro k hk
    exact hDigit k.val (by have hh:=k.isLt;omega)
  let a : Fin (N x+1) → ℕ:=fun i=>
    if i.val < s x then t x/(d x+2)^i.val%(d x+2) else
      if i.val=s x then r x-(∑ k : Fin (s x),t x/(d x+2)^k.val%(d x+2)) else 0
  have hEntry (i : Fin (N x+1)) : prefixAddressEntry s d r t (x,i.val)=a i := by
    simp only [prefixAddressEntry,hDigit i.val (by have hh:=i.isLt;omega),hWeight,a]
  have hSum : homogeneousPrefixAddress N s d r t x=
      ∑ i : Fin (N x+1),a i*(d x+2)^i.val := by
    rw [homogeneousPrefixAddress,boundedBinarySum_of_le _ _ x hLength]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hEntry i,boundedKroneckerPower_of_le x (d x+2) i.val (by have hh:=i.isLt;omega)]
  have hBound (i : Fin (N x+1)) : a i < d x+2 := by
    dsimp only [a]
    split_ifs
    · exact Nat.mod_lt _ (by omega)
    · have hh:=Nat.sub_le (r x) (∑ k : Fin (s x),t x/(d x+2)^k.val%(d x+2))
      omega
    · omega
  let digits : Fin (N x+1) → Fin (d x+2):=fun i=>⟨a i,hBound i⟩
  let code : Fin ((d x+2)^(N x+1)):=finFunctionFinEquiv digits
  have hCode : code.val=homogeneousPrefixAddress N s d r t x :=
    (finFunctionFinEquiv_apply digits).trans hSum.symm
  refine ⟨by rw [←hCode];exact code.isLt,?_⟩
  intro i
  have hh:=congrArg (fun f : Fin (N x+1) → Fin (d x+2)=>(f i).val)
    (Equiv.symm_apply_apply finFunctionFinEquiv digits)
  change code.val/(d x+2)^i.val%(d x+2)=a i at hh
  rw [hCode] at hh
  exact hh
end APSCounting893.Main
end Component_2

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution (N s d r t : Word → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hs : ComputableTidilyInPolyTime s encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hr : ComputableTidilyInPolyTime r encBits encNat)
    (ht : ComputableTidilyInPolyTime t encBits encNat) :
    ∃ address : Word → ℕ,ComputableTidilyInPolyTime address encBits encNat ∧
      ∀ x,N x+1 ≤ x.length → s x ≤ N x → r x ≤ d x →
        address x < (d x+2)^(N x+1) ∧
        ∀ i : Fin (N x+1),
          address x/(d x+2)^i.val%(d x+2)=
            if i.val < s x then t x/(d x+2)^i.val%(d x+2) else
              if i.val=s x then r x-(∑ k : Fin (s x),t x/(d x+2)^k.val%(d x+2)) else 0 := by
  exact native_homogeneous_prefix_address_proof N s d r t hN hs hd hr ht
