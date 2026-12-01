-- Prove2me | solution 1 for APSCounting893.Main.prime_field_generator_power
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T21:10:34.258136+00:00
-- url     : https://prove2.me/submissions/39f590de-024e-4d5a-b94a-0dc47932d916

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.List.GetD
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
noncomputable def naturalCoefficientPolynomial (R : Type) [CommSemiring R] (cs:List ℕ) : Polynomial R :=
  ∑ i∈Finset.range cs.length,Polynomial.monomial i (cs.getD i 0:R)
lemma natural_coefficient_polynomial_coeff {R : Type} [CommSemiring R] (cs:List ℕ) (k:ℕ) :
    (naturalCoefficientPolynomial R cs).coeff k=(cs.getD k 0:R) := by
  classical
  unfold naturalCoefficientPolynomial
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hk:k<cs.length
  · simp [hk]
  · have hGet : cs.getD k 0=0 := List.getD_eq_default cs 0 (by omega)
    simp [hk,hGet]
def naturalPolynomialConvolution (q : List ℕ × (List ℕ × ℕ)) : ℕ :=
  ((List.range q.1.length).map (fun i=>
    if i≤q.2.2 then q.1.getD i 0*q.2.1.getD (q.2.2-i) 0 else 0)).sum
lemma natural_polynomial_convolution_spec {R : Type} [CommSemiring R] (g h:List ℕ) (k:ℕ) :
    (naturalCoefficientPolynomial R g*naturalCoefficientPolynomial R h).coeff k=
      (naturalPolynomialConvolution (g,(h,k)):R) := by
  classical
  have hSum (n:ℕ) :
      (((List.range n).map (fun i=>if i≤k then g.getD i 0*h.getD (k-i) 0 else 0)).sum:R)=
        ∑ i∈Finset.range n,((if i≤k then g.getD i 0*h.getD (k-i) 0 else 0):ℕ) := by
    induction n with
    | zero=>simp
    | succ n ih=>
        simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_cons,
          List.sum_nil,add_zero,Nat.cast_add,Finset.sum_range_succ,ih]
  change _=(((List.range g.length).map (fun i=>if i≤k then g.getD i 0*h.getD (k-i) 0 else 0)).sum:R)
  rw [hSum]
  change ((∑ i∈Finset.range g.length,Polynomial.monomial i (g.getD i 0:R))*
    naturalCoefficientPolynomial R h).coeff k=_
  rw [Finset.sum_mul,Polynomial.finsetSum_coeff,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Polynomial.C_mul_X_pow_eq_monomial,mul_assoc,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul']
  by_cases hik:i≤k <;>
    simp [hik,natural_coefficient_polynomial_coeff,Nat.cast_mul]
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
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_modAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact binary_mod' (binary_add' hi.snd'.fst' hi.snd'.snd') hi.fst'

lemma native_modMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact binary_mod' (binary_mul' hi.snd'.fst' hi.snd'.snd') hi.fst'

lemma native_modSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  have hp := hi.fst'
  exact binary_mod' (binary_sub' (binary_add' (binary_mod' hi.snd'.fst' hp) hp)
    (binary_mod' hi.snd'.snd' hp)) hp

lemma native_modSigned : ComputableTidilyInPolyTime
    (fun q : ℕ × (Bool × ℕ) => modSigned q.1 q.2)
    (encPair encNat (encPair encBool encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encBool encNat))
  have hnegative := native_modSub.comp (hi.fst'.prod ((const 0).prod hi.snd'.snd'))
  have hpositive := binary_mod' hi.snd'.snd' hi.fst'
  exact hi.snd'.fst'.cond hnegative hpositive

lemma native_residueJetAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  exact (native_modAdd.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))).prod
    (native_modAdd.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.snd')))

lemma native_residueJetSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  exact (native_modSub.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))).prod
    (native_modSub.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.snd')))

lemma native_residueJetMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  have hprod := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))
  have hleft := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.snd'))
  have hright := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.fst'))
  exact hprod.prod (native_modAdd.comp (hi.fst'.prod (hleft.prod hright)))

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_residueFractionAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionAdd residueJetAdd residueJetMul modAdd modMul encResidueFraction encResidueJet
  fun_prop

lemma native_residueFractionSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionSub residueJetSub residueJetMul modAdd modMul modSub encResidueFraction encResidueJet
  fun_prop

lemma native_residueFractionMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionMul residueJetMul modAdd modMul encResidueFraction encResidueJet
  fun_prop

lemma native_residueFractionDiv : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionDiv q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionDiv residueJetMul modAdd modMul encResidueFraction encResidueJet
  fun_prop

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_getElem_binary {α γ : Type} (encA : α ↪ Word) (encI : γ ↪ Word)
    (list : γ → List α) (index : γ → ℕ) (fallback : α)
    (hl : ComputableTidilyInPolyTime list encI (encList encA))
    (hi : ComputableTidilyInPolyTime index encI encNat) :
    ComputableTidilyInPolyTime (fun x => (list x)[index x]?) encI (encOption encA) := by
  have hlen := unary_to_binary.comp ((length_list encA).comp hl)
  have hguard := binary_lt' hi hlen
  have hget := (optionSome encA).comp (listGetD_binary fallback hl hi)
  have hh := hguard.ite_decide hget (const (none : Option α))
  apply hh.of_enc_eq
  intro x
  by_cases h : index x < (list x).length
  · simp [h,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  · simp [h,List.getElem?_eq_none (by omega : (list x).length ≤ index x)]

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev PolynomialConvolutionQuery := List ℕ × (List ℕ × ℕ)
def encPolynomialConvolutionQuery : PolynomialConvolutionQuery ↪ Word :=
  encPair (encList encNat) (encPair (encList encNat) encNat)
lemma natural_polynomial_convolution_native :
    ComputableTidilyInPolyTime naturalPolynomialConvolution encPolynomialConvolutionQuery encNat := by
  have hQ:=id' (encIn:=encPolynomialConvolutionQuery)
  have hRange:=native_bounded_sum_range.comp ((length_list encNat).comp hQ.fst')
  have hOuter:=fst encPolynomialConvolutionQuery encNat
  have hI:=snd encPolynomialConvolutionQuery encNat
  have hLeft:=listGetD_binary (encA:=encNat) 0 hOuter.fst' hI
  have hRight:=listGetD_binary (encA:=encNat) 0 hOuter.snd'.fst'
    (binary_sub' hOuter.snd'.snd' hI)
  have hTerm:=ite_decide (binary_le' hI hOuter.snd'.snd')
    (binary_mul' hLeft hRight) (const 0)
  exact binary_sum.comp (mapWithInput hRange hTerm)
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
def naturalMonicPositiveCheck (cs:List ℕ) : Bool :=
  decide (2≤cs.length ∧ cs.getD (cs.length-1) 0=1)
lemma natural_coefficient_polynomial_monic {R:Type} [CommRing R] [Nontrivial R]
    (cs:List ℕ) (h:naturalMonicPositiveCheck cs=true) :
    (naturalCoefficientPolynomial R cs).Monic ∧
      (naturalCoefficientPolynomial R cs).natDegree=cs.length-1 ∧
      0 < (naturalCoefficientPolynomial R cs).natDegree := by
  have hs:2≤cs.length ∧ cs.getD (cs.length-1) 0=1 := by
    simpa [naturalMonicPositiveCheck] using h
  have hCoeff:(naturalCoefficientPolynomial R cs).coeff (cs.length-1)=1 := by
    rw [natural_coefficient_polynomial_coeff,hs.2,Nat.cast_one]
  have hDegree:(naturalCoefficientPolynomial R cs).natDegree≤cs.length-1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [natural_coefficient_polynomial_coeff]
    have hGet:cs.getD k 0=0 := List.getD_eq_default cs 0 (by omega)
    rw [hGet,Nat.cast_zero]
  have hExact:=Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hDegree (hCoeff ▸ one_ne_zero)
  exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hDegree hCoeff,hExact,by omega⟩
def primeFieldPolynomialCoefficients (p:ℕ) (f:Polynomial (ZMod p)) : List ℕ :=
  (List.range (f.natDegree+1)).map (fun i=>(f.coeff i).val)
lemma prime_field_polynomial_coefficients_getD (p:ℕ) (hp:p.Prime)
    (f:Polynomial (ZMod p)) (k:ℕ) :
    (primeFieldPolynomialCoefficients p f).getD k 0=(f.coeff k).val := by
  letI : Fact p.Prime:=⟨hp⟩
  by_cases hk:k<f.natDegree+1
  · simp [primeFieldPolynomialCoefficients,List.getD_eq_getElem?_getD,hk]
  · have hf:f.coeff k=0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hGet:(primeFieldPolynomialCoefficients p f).getD k 0=0 :=
      List.getD_eq_default _ 0 (by simp [primeFieldPolynomialCoefficients];omega)
    rw [hGet,hf,ZMod.val_zero]
lemma prime_field_polynomial_coefficients_reconstruct (p:ℕ) (hp:p.Prime)
    (f:Polynomial (ZMod p)) :
    naturalCoefficientPolynomial (ZMod p) (primeFieldPolynomialCoefficients p f)=f := by
  letI : Fact p.Prime:=⟨hp⟩
  apply Polynomial.ext
  intro k
  rw [natural_coefficient_polynomial_coeff,prime_field_polynomial_coefficients_getD p hp]
  exact ZMod.natCast_zmod_val _
lemma prime_field_polynomial_coefficients_monic (p:ℕ) (hp:p.Prime)
    (f:Polynomial (ZMod p)) (hf:f.Monic) (hd:0 < f.natDegree) :
    naturalMonicPositiveCheck (primeFieldPolynomialCoefficients p f)=true := by
  letI : Fact p.Prime:=⟨hp⟩
  have hLen:(primeFieldPolynomialCoefficients p f).length=f.natDegree+1 := by
    simp [primeFieldPolynomialCoefficients]
  have hLast:(primeFieldPolynomialCoefficients p f).getD
      ((primeFieldPolynomialCoefficients p f).length-1) 0=1 := by
    rw [hLen,Nat.add_sub_cancel,prime_field_polynomial_coefficients_getD p hp,
      Polynomial.coeff_natDegree,hf.leadingCoeff,ZMod.val_one]
  simp only [naturalMonicPositiveCheck,decide_eq_true_eq]
  exact ⟨by omega,hLast⟩
lemma prime_field_polynomial_coefficients_bounded (p:ℕ) (hp:p.Prime)
    (f:Polynomial (ZMod p)) :
    ∀ a∈primeFieldPolynomialCoefficients p f,a < p := by
  letI : Fact p.Prime:=⟨hp⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
  exact ZMod.val_lt _
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
def modularPolynomialShift (q:ℕ × (List ℕ × List ℕ)) : List ℕ :=
  let p:=max 2 q.1
  let d:=q.2.1.length-1
  (List.range d).map (fun i=>
    (((if i=0 then 0 else q.2.2.getD (i-1) 0)%p+p-
      (q.2.2.getD (d-1) 0*q.2.1.getD i 0)%p)%p))
lemma modular_polynomial_sub_cast (p a b:ℕ) (hp:0 < p) :
    (((a%p+p-b%p)%p:ℕ):ZMod p)=(a:ZMod p)-(b:ZMod p) := by
  have hLe:b%p≤a%p+p := (Nat.mod_lt b hp).le.trans (Nat.le_add_left _ _)
  rw [ZMod.natCast_mod,Nat.cast_sub hLe,Nat.cast_add]
  simp only [ZMod.natCast_mod,ZMod.natCast_self,add_zero]
lemma modular_polynomial_shift_length (q:ℕ × (List ℕ × List ℕ)) :
    (modularPolynomialShift q).length=q.2.1.length-1 := by
  simp [modularPolynomialShift]
lemma modular_polynomial_shift_coefficients_bounded (q:ℕ × (List ℕ × List ℕ)) :
    ∀a∈modularPolynomialShift q,a < max 2 q.1 := by
  intro a ha
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
  exact Nat.mod_lt _ (lt_of_lt_of_le (by decide:0 < 2) (le_max_left _ _))
lemma modular_polynomial_shift_coefficient (p:ℕ) (hp:p.Prime) (f r:List ℕ)
    (k:ℕ) (hk:k < f.length-1) :
    (naturalCoefficientPolynomial (ZMod p) (modularPolynomialShift (p,(f,r)))).coeff k=
      ((if k=0 then 0 else r.getD (k-1) 0):ZMod p)-
        (r.getD (f.length-1-1) 0:ZMod p)*(f.getD k 0:ZMod p) := by
  have hP:max 2 p=p:=max_eq_right hp.two_le
  rw [natural_coefficient_polynomial_coeff]
  simp only [modularPolynomialShift,hP,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range hk,Option.map_some,Option.getD_some]
  rw [modular_polynomial_sub_cast p _ _ hp.pos,Nat.cast_mul]
  by_cases hz:k=0 <;> simp only [hz,ite_true,ite_false,Nat.cast_zero]
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
abbrev ModularPolynomialAddScaleQuery:=ℕ × (List ℕ × (List ℕ × (ℕ × List ℕ)))
def modularPolynomialAddScale (q:ModularPolynomialAddScaleQuery) : List ℕ :=
  (List.range (q.2.1.length-1)).map
    (fun i=>(q.2.2.1.getD i 0+q.2.2.2.1*q.2.2.2.2.getD i 0)%max 2 q.1)
lemma modular_polynomial_add_scale_length (q:ModularPolynomialAddScaleQuery) :
    (modularPolynomialAddScale q).length=q.2.1.length-1 := by
  simp [modularPolynomialAddScale]
lemma modular_polynomial_add_scale_bounded (q:ModularPolynomialAddScaleQuery) :
    ∀a∈modularPolynomialAddScale q,a < max 2 q.1 := by
  intro a ha
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
  exact Nat.mod_lt _ (lt_of_lt_of_le (by decide:0 < 2) (le_max_left _ _))
lemma modular_polynomial_add_scale_correct (p:ℕ) (hp:p.Prime) (f r s:List ℕ) (a:ℕ)
    (hr:r.length≤f.length-1) (hs:s.length≤f.length-1) :
    naturalCoefficientPolynomial (ZMod p) (modularPolynomialAddScale (p,(f,(r,(a,s)))))=
      naturalCoefficientPolynomial (ZMod p) r+
        Polynomial.C (a:ZMod p)*naturalCoefficientPolynomial (ZMod p) s := by
  apply Polynomial.ext
  intro k
  rw [Polynomial.coeff_add,Polynomial.coeff_C_mul]
  simp only [natural_coefficient_polynomial_coeff]
  by_cases hk:k < f.length-1
  · simp only [modularPolynomialAddScale,max_eq_right hp.two_le,List.getD_eq_getElem?_getD,
      List.getElem?_map,List.getElem?_range hk,Option.map_some,Option.getD_some,
      ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul]
  · have hOut:(modularPolynomialAddScale (p,(f,(r,(a,s))))).getD k 0=0 :=
      List.getD_eq_default _ 0 (by rw [modular_polynomial_add_scale_length];exact Nat.le_of_not_gt hk)
    have hR:r.getD k 0=0 := List.getD_eq_default r 0 (by omega)
    have hS:s.getD k 0=0 := List.getD_eq_default s 0 (by omega)
    simp only [hOut,hR,hS,Nat.cast_zero,mul_zero,add_zero]
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_power_modulus : ComputableTidilyInPolyTime (fun p : ℕ => max 2 p) encNat encNat := by
  have hi := id' (encIn:=encNat)
  have hc := binary_le' (const 2) hi
  have hh := ite_decide hc hi (const 2)
  apply hh.of_enc_eq
  intro p
  by_cases hp : 2 ≤ p
  · simp only [if_pos hp,max_eq_right hp]
  · simp only [if_neg hp,max_eq_left (by omega : p ≤ 2)]

lemma power_modulus_bits (p : ℕ) : (max 2 p).bits.length ≤ p.bits.length+2 := by
  by_cases hp : 2 ≤ p
  · rw [max_eq_right hp];omega
  · rw [max_eq_left (by omega : p ≤ 2)]
    change 2 ≤ p.bits.length+2
    omega

end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev ModularPolynomialShiftQuery:=ℕ × (List ℕ × List ℕ)
def encModularPolynomialShiftQuery : ModularPolynomialShiftQuery ↪ Word :=
  encPair encNat (encPair (encList encNat) (encList encNat))
lemma native_modular_polynomial_shift :
    ComputableTidilyInPolyTime modularPolynomialShift encModularPolynomialShiftQuery (encList encNat) := by
  have hQ:=id' (encIn:=encModularPolynomialShiftQuery)
  have hDUnary:=unary_sub.comp (((length_list encNat).comp hQ.snd'.fst').prod (const 1))
  have hRange:=native_bounded_sum_range.comp hDUnary
  have hOuter:=fst encModularPolynomialShiftQuery encNat
  have hI:=snd encModularPolynomialShiftQuery encNat
  have hD:=unary_to_binary.comp (hDUnary.comp hOuter)
  have hP:=native_power_modulus.comp hOuter.fst'
  have hPrevious:=listGetD_binary (encA:=encNat) 0 hOuter.snd'.snd' (binary_sub' hI (const 1))
  have hA:=ite_decide (decide_eq' hI (const 0)) (const 0) hPrevious
  have hLast:=listGetD_binary (encA:=encNat) 0 hOuter.snd'.snd' (binary_sub' hD (const 1))
  have hF:=listGetD_binary (encA:=encNat) 0 hOuter.snd'.fst' hI
  have hTerm:=binary_mod'
    (binary_sub' (binary_add' (binary_mod' hA hP) hP)
      (binary_mod' (binary_mul' hLast hF) hP)) hP
  exact mapWithInput hRange hTerm
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def encModularPolynomialAddScaleQuery : ModularPolynomialAddScaleQuery ↪ Word :=
  encPair encNat (encPair (encList encNat) (encPair (encList encNat) (encPair encNat (encList encNat))))
lemma native_modular_polynomial_add_scale :
    ComputableTidilyInPolyTime modularPolynomialAddScale encModularPolynomialAddScaleQuery (encList encNat) := by
  have hQ:=id' (encIn:=encModularPolynomialAddScaleQuery)
  have hD:=unary_sub.comp (((length_list encNat).comp hQ.snd'.fst').prod (const 1))
  have hRange:=native_bounded_sum_range.comp hD
  have hOuter:=fst encModularPolynomialAddScaleQuery encNat
  have hI:=snd encModularPolynomialAddScaleQuery encNat
  have hP:=native_power_modulus.comp hOuter.fst'
  have hR:=listGetD_binary (encA:=encNat) 0 hOuter.snd'.snd'.fst' hI
  have hS:=listGetD_binary (encA:=encNat) 0 hOuter.snd'.snd'.snd'.snd' hI
  have hA:=hOuter.snd'.snd'.snd'.fst'
  exact mapWithInput hRange (binary_mod' (binary_add' hR (binary_mul' hA hS)) hP)
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def boundedAll (n : Word → ℕ) (test : Word × ℕ → Bool) (x : Word) : Bool:=
  decide (boundedBinarySum n (fun q=>if test q then 0 else 1) x=0)
lemma native_boundedAll (n : Word → ℕ) (test : Word × ℕ → Bool)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (ht : ComputableTidilyInPolyTime test (encPair encBits encNat) encBool) :
    ComputableTidilyInPolyTime (boundedAll n test) encBits encBool:=
  decide_eq' (native_boundedBinarySum n (fun q=>if test q then 0 else 1)
    hn (ht.cond (const 0) (const 1))) (const 0)
lemma boundedAll_correct (n : Word → ℕ) (test : Word × ℕ → Bool) (x : Word)
    (hn : n x ≤ x.length) : boundedAll n test x=true ↔ ∀ i : Fin (n x),test (x,i.val)=true := by
  unfold boundedAll
  rw [decide_eq_true_eq,boundedBinarySum_of_le _ _ x hn,Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ,true_implies]
  constructor
  · intro h i
    have hh:=h i
    cases hi : test (x,i.val) <;> simp only [hi,Bool.false_eq_true,ite_false,ite_true] at hh ⊢
    omega
  · intro h i
    simp only [h i,ite_true]
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev PolynomialProductQuery := ℕ × (List ℕ × (List ℕ × List ℕ))
def encPolynomialProductQuery : PolynomialProductQuery ↪ Word :=
  encPair encNat (encPair (encList encNat) (encPair (encList encNat) (encList encNat)))
def naturalPolynomialProductCheck (q:PolynomialProductQuery) : Bool :=
  (List.range (q.2.1.length+q.2.2.1.length+q.2.2.2.length)).all (fun i=>
    decide (q.2.1.getD i 0%q.1=naturalPolynomialConvolution (q.2.2.1,(q.2.2.2,i))%q.1))
lemma natural_polynomial_product_check_native :
    ComputableTidilyInPolyTime naturalPolynomialProductCheck encPolynomialProductQuery encBool := by
  have hQ:=id' (encIn:=encPolynomialProductQuery)
  have hSize:=unary_add.comp
    ((unary_add.comp (((length_list encNat).comp hQ.snd'.fst').prod
      ((length_list encNat).comp hQ.snd'.snd'.fst'))).prod
      ((length_list encNat).comp hQ.snd'.snd'.snd'))
  have hRange:=native_bounded_sum_range.comp hSize
  have hOuter:=fst encPolynomialProductQuery encNat
  have hI:=snd encPolynomialProductQuery encNat
  have hF:=listGetD_binary (encA:=encNat) 0 hOuter.snd'.fst' hI
  have hConvolution:=natural_polynomial_convolution_native.comp
    (hOuter.snd'.snd'.fst'.prod (hOuter.snd'.snd'.snd'.prod hI))
  exact allWithInput hRange
    (decide_eq' (binary_mod' hF hOuter.fst') (binary_mod' hConvolution hOuter.fst'))
end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
def modularPolynomialMultiplyStep (q:PolynomialProductQuery) (r:List ℕ) (a:ℕ) : List ℕ :=
  modularPolynomialAddScale (q.1,(q.2.1,(
    modularPolynomialShift (q.1,(q.2.1,r)),(a,q.2.2.2))))
def modularPolynomialMultiply (q:PolynomialProductQuery) : List ℕ :=
  q.2.2.1.reverse.foldl (modularPolynomialMultiplyStep q)
    (List.replicate (q.2.1.length-1) 0)
lemma modular_polynomial_multiply_step_length (q:PolynomialProductQuery) (r:List ℕ) (a:ℕ) :
    (modularPolynomialMultiplyStep q r a).length=q.2.1.length-1 := by
  exact modular_polynomial_add_scale_length _
lemma modular_polynomial_multiply_step_bounded (q:PolynomialProductQuery) (r:List ℕ) (a:ℕ) :
    ∀b∈modularPolynomialMultiplyStep q r a,b < max 2 q.1 := by
  exact modular_polynomial_add_scale_bounded _
lemma modular_polynomial_multiply_step_outer (p:ℕ) (f g g' h:List ℕ) (r:List ℕ) (a:ℕ) :
    modularPolynomialMultiplyStep (p,(f,(g,h))) r a=
      modularPolynomialMultiplyStep (p,(f,(g',h))) r a := rfl
lemma modular_polynomial_multiply_nil (p:ℕ) (f h:List ℕ) :
    modularPolynomialMultiply (p,(f,([],h)))=List.replicate (f.length-1) 0 := rfl
lemma modular_polynomial_multiply_cons (p:ℕ) (f g h:List ℕ) (a:ℕ) :
    modularPolynomialMultiply (p,(f,(a::g,h)))=
      modularPolynomialMultiplyStep (p,(f,(g,h))) (modularPolynomialMultiply (p,(f,(g,h)))) a := by
  simp only [modularPolynomialMultiply,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rfl
lemma modular_polynomial_multiply_length (p:ℕ) (f g h:List ℕ) :
    (modularPolynomialMultiply (p,(f,(g,h)))).length=f.length-1 := by
  induction g with
  | nil=>simp [modular_polynomial_multiply_nil]
  | cons a g ih=>rw [modular_polynomial_multiply_cons];exact modular_polynomial_multiply_step_length _ _ _
lemma modular_polynomial_multiply_bounded (p:ℕ) (f g h:List ℕ) :
    ∀a∈modularPolynomialMultiply (p,(f,(g,h))),a < max 2 p := by
  induction g with
  | nil=>
    intro a ha
    have hA:a=0 := (List.mem_replicate.mp ha).2
    rw [hA]
    exact lt_of_lt_of_le (by decide:0 < 2) (le_max_left _ _)
  | cons a g ih=>
    rw [modular_polynomial_multiply_cons]
    exact modular_polynomial_multiply_step_bounded _ _ _
end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma modular_polynomial_vector_encoded_length (p:ℕ) (xs:List ℕ)
    (hBound:∀a∈xs,a < max 2 p) :
    (encList encNat xs).length≤xs.length*(2*p.bits.length+5) := by
  have hEach:∀a∈xs,(encNat a).length≤p.bits.length+2 := by
    intro a ha
    have hB:a.bits.length≤p.bits.length+2 := by
      have hh:a.bits.length≤(max 2 p).bits.length := by
        simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (hBound a ha).le
      exact hh.trans (power_modulus_bits p)
    simpa only [encNat_apply] using hB
  calc
    _ ≤ xs.length*(2*(p.bits.length+2)+1) := length_encList_le encNat xs hEach
    _ = _ := by ring

lemma modular_polynomial_multiply_step_encoded_length (q:PolynomialProductQuery) (r:List ℕ) (a:ℕ) :
    (encList encNat (modularPolynomialMultiplyStep q r a)).length≤
      (q.2.1.length-1)*(2*q.1.bits.length+5) := by
  have hh:=modular_polynomial_vector_encoded_length q.1 _
    (modular_polynomial_multiply_step_bounded q r a)
  rwa [modular_polynomial_multiply_step_length] at hh
end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_modular_polynomial_multiply_step :
    ComputableTidilyInPolyTime
      (fun q:(PolynomialProductQuery × List ℕ) × ℕ=>modularPolynomialMultiplyStep q.1.1 q.1.2 q.2)
      (encPair (encPair encPolynomialProductQuery (encList encNat)) encNat) (encList encNat) := by
  have hQ:=id' (encIn:=encPair (encPair encPolynomialProductQuery (encList encNat)) encNat)
  have hP:=hQ.fst'.fst'.fst'
  have hF:=hQ.fst'.fst'.snd'.fst'
  have hH:=hQ.fst'.fst'.snd'.snd'.snd'
  have hShift:=native_modular_polynomial_shift.comp (hP.prod (hF.prod hQ.fst'.snd'))
  exact native_modular_polynomial_add_scale.comp (hP.prod (hF.prod (hShift.prod (hQ.snd'.prod hH))))
lemma modular_polynomial_multiply_growth (q:PolynomialProductQuery) :
    (q.2.1.length-1)*(2*q.1.bits.length+5)≤10*((encPolynomialProductQuery q).length+1)^2 := by
  have hP:=length_le_encPair_left encNat
    (encPair (encList encNat) (encPair (encList encNat) (encList encNat))) q
  have hF:=length_le_encPair_left (encList encNat)
    (encPair (encList encNat) (encList encNat)) q.2
  have hTail:=length_le_encPair_right encNat
    (encPair (encList encNat) (encPair (encList encNat) (encList encNat))) q
  have hCount:=length_le_length_encList encNat q.2.1
  have hPB:q.1.bits.length≤(encPolynomialProductQuery q).length := by
    simpa only [encNat_apply,encPolynomialProductQuery] using hP
  have hFB:q.2.1.length≤(encPolynomialProductQuery q).length := by
    simpa only [encPolynomialProductQuery] using hCount.trans (hF.trans hTail)
  have hA:q.2.1.length-1≤(encPolynomialProductQuery q).length+1 := by omega
  have hB:2*q.1.bits.length+5≤5*((encPolynomialProductQuery q).length+1) := by omega
  have hProd:=Nat.mul_le_mul hA hB
  nlinarith
lemma native_modular_polynomial_multiply :
    ComputableTidilyInPolyTime modularPolynomialMultiply encPolynomialProductQuery (encList encNat) := by
  have hQ:=id' (encIn:=encPolynomialProductQuery)
  have hD:=unary_sub.comp (((length_list encNat).comp hQ.snd'.fst').prod (const 1))
  have hInit:=replicate hD (const (encMid:=encNat) 0)
  have hList:=(listReverse encNat).comp hQ.snd'.snd'.fst'
  apply foldlWithInput_of_bounded_growth
    (growth:=fun q:PolynomialProductQuery=>(q.2.1.length-1)*(2*q.1.bits.length+5))
    hInit ⟨hList,native_modular_polynomial_multiply_step,inferInstance,inferInstance⟩
  refine ⟨PolyBounded.of_forall_le 10 2 modular_polynomial_multiply_growth,?_⟩
  intro q state a ha
  exact (modular_polynomial_multiply_step_encoded_length q state a).trans (Nat.le_add_left _ _)
end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
abbrev ModularPolynomialPowerQuery:=ℕ × (List ℕ × ℕ)
def modularPolynomialPowerStep (q:ModularPolynomialPowerQuery)
    (state:List ℕ × List ℕ) (b:Bool) : List ℕ × List ℕ :=
  (modularPolynomialMultiply (q.1,(q.2.1,(state.1,if b then state.2 else [1]))),
   modularPolynomialMultiply (q.1,(q.2.1,(state.2,state.2))))
def modularPolynomialGeneratorPower (q:ModularPolynomialPowerQuery) : List ℕ :=
  let state:=q.2.2.bits.foldl (modularPolynomialPowerStep q)
    ([1],modularPolynomialShift (q.1,(q.2.1,[1])))
  modularPolynomialMultiply (q.1,(q.2.1,(state.1,[1])))
lemma modular_polynomial_power_step_lengths (q:ModularPolynomialPowerQuery)
    (state:List ℕ × List ℕ) (b:Bool) :
    (modularPolynomialPowerStep q state b).1.length=q.2.1.length-1 ∧
      (modularPolynomialPowerStep q state b).2.length=q.2.1.length-1 := by
  exact ⟨modular_polynomial_multiply_length _ _ _ _,modular_polynomial_multiply_length _ _ _ _⟩
lemma modular_polynomial_generator_power_length (q:ModularPolynomialPowerQuery) :
    (modularPolynomialGeneratorPower q).length=q.2.1.length-1 :=
  modular_polynomial_multiply_length _ _ _ _
lemma modular_polynomial_generator_power_bounded (q:ModularPolynomialPowerQuery) :
    ∀a∈modularPolynomialGeneratorPower q,a < max 2 q.1 :=
  modular_polynomial_multiply_bounded _ _ _ _
end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def encModularPolynomialPowerQuery : ModularPolynomialPowerQuery ↪ Word :=
  encPair encNat (encPair (encList encNat) encNat)
lemma native_modular_polynomial_power_step :
    ComputableTidilyInPolyTime
      (fun q:(ModularPolynomialPowerQuery × (List ℕ × List ℕ)) × Bool=>
        modularPolynomialPowerStep q.1.1 q.1.2 q.2)
      (encPair (encPair encModularPolynomialPowerQuery (encPair (encList encNat) (encList encNat))) encBool)
      (encPair (encList encNat) (encList encNat)) := by
  have hQ:=id' (encIn:=encPair
    (encPair encModularPolynomialPowerQuery (encPair (encList encNat) (encList encNat))) encBool)
  have hP:=hQ.fst'.fst'.fst'
  have hF:=hQ.fst'.fst'.snd'.fst'
  have hA:=hQ.fst'.snd'.fst'
  have hB:=hQ.fst'.snd'.snd'
  have hChoice:=hQ.snd'.cond hB (const [1])
  have hFirst:=native_modular_polynomial_multiply.comp (hP.prod (hF.prod (hA.prod hChoice)))
  have hSecond:=native_modular_polynomial_multiply.comp (hP.prod (hF.prod (hB.prod hB)))
  exact hFirst.prod hSecond
lemma modular_polynomial_power_step_encoded_length (q:ModularPolynomialPowerQuery)
    (state:List ℕ × List ℕ) (b:Bool) :
    (encPair (encList encNat) (encList encNat) (modularPolynomialPowerStep q state b)).length≤
      3*((q.2.1.length-1)*(2*q.1.bits.length+5))+1 := by
  have hFirst:=modular_polynomial_vector_encoded_length q.1 _
    (modular_polynomial_multiply_bounded q.1 q.2.1 state.1 (if b then state.2 else [1]))
  have hSecond:=modular_polynomial_vector_encoded_length q.1 _
    (modular_polynomial_multiply_bounded q.1 q.2.1 state.2 state.2)
  rw [modular_polynomial_multiply_length] at hFirst hSecond
  change (encPair (encList encNat) (encList encNat)
    (modularPolynomialMultiply (q.1,(q.2.1,(state.1,if b then state.2 else [1]))),
     modularPolynomialMultiply (q.1,(q.2.1,(state.2,state.2))))).length≤_
  rw [length_encPair]
  dsimp only
  omega
lemma modular_polynomial_power_growth_bound (m b l:ℕ) (hm:m≤l) (hb:b≤l) :
    3*((m-1)*(2*b+5))+1≤31*(l+1)^2 := by
  have hA:m-1≤l+1 := by omega
  have hB:2*b+5≤5*(l+1) := by omega
  have hProd:=Nat.mul_le_mul hA hB
  nlinarith
lemma modular_polynomial_power_growth (q:ModularPolynomialPowerQuery) :
    3*((q.2.1.length-1)*(2*q.1.bits.length+5))+1≤
      31*((encModularPolynomialPowerQuery q).length+1)^2 := by
  have hP:=length_le_encPair_left encNat (encPair (encList encNat) encNat) q
  have hF:=length_le_encPair_left (encList encNat) encNat q.2
  have hTail:=length_le_encPair_right encNat (encPair (encList encNat) encNat) q
  have hCount:=length_le_length_encList encNat q.2.1
  have hPB:q.1.bits.length≤(encModularPolynomialPowerQuery q).length := by
    simpa only [encNat_apply,encModularPolynomialPowerQuery] using hP
  have hFB:q.2.1.length≤(encModularPolynomialPowerQuery q).length := by
    simpa only [encModularPolynomialPowerQuery] using hCount.trans (hF.trans hTail)
  exact modular_polynomial_power_growth_bound _ _ _ hFB hPB
lemma native_modular_polynomial_generator_power :
    ComputableTidilyInPolyTime modularPolynomialGeneratorPower
      encModularPolynomialPowerQuery (encList encNat) := by
  have hQ:=id' (encIn:=encModularPolynomialPowerQuery)
  have hB:=native_modular_polynomial_shift.comp (hQ.fst'.prod (hQ.snd'.fst'.prod (const [1])))
  have hInit:=(const (encIn:=encModularPolynomialPowerQuery) (encMid:=encList encNat) [1]).prod hB
  have hList:=natBits.comp hQ.snd'.snd'
  have hFold : ComputableTidilyInPolyTime
      (fun q:ModularPolynomialPowerQuery=>q.2.2.bits.foldl (modularPolynomialPowerStep q)
        ([1],modularPolynomialShift (q.1,(q.2.1,[1]))))
      encModularPolynomialPowerQuery (encPair (encList encNat) (encList encNat)) := by
    apply foldlWithInput_of_bounded_growth
      (growth:=fun q:ModularPolynomialPowerQuery=>3*((q.2.1.length-1)*(2*q.1.bits.length+5))+1)
      hInit ⟨hList,native_modular_polynomial_power_step,inferInstance,inferInstance⟩
    refine ⟨PolyBounded.of_forall_le 31 2 modular_polynomial_power_growth,?_⟩
    intro q state b hb
    exact (modular_polynomial_power_step_encoded_length q state b).trans (Nat.le_add_left _ _)
  exact native_modular_polynomial_multiply.comp
    (hQ.fst'.prod (hQ.snd'.fst'.prod (hFold.fst'.prod (const [1]))))
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma natural_coefficient_polynomial_X_mul_coeff (p:ℕ) (r:List ℕ) (k:ℕ) :
    (Polynomial.X*naturalCoefficientPolynomial (ZMod p) r).coeff k=
      (if k=0 then 0 else (r.getD (k-1) 0:ZMod p)) := by
  cases k with
  | zero=>simp [Polynomial.coeff_X_mul_zero]
  | succ k=>simp [Polynomial.coeff_X_mul,natural_coefficient_polynomial_coeff]
lemma modular_polynomial_shift_identity (p:ℕ) (hp:p.Prime) (f r:List ℕ)
    (hf:naturalMonicPositiveCheck f=true) (hr:r.length≤f.length-1) :
    naturalCoefficientPolynomial (ZMod p) (modularPolynomialShift (p,(f,r)))=
      Polynomial.X*naturalCoefficientPolynomial (ZMod p) r-
        Polynomial.C (r.getD (f.length-1-1) 0:ZMod p)*naturalCoefficientPolynomial (ZMod p) f := by
  have hs:2≤f.length ∧ f.getD (f.length-1) 0=1 := by
    simpa [naturalMonicPositiveCheck] using hf
  apply Polynomial.ext
  intro k
  rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul,natural_coefficient_polynomial_X_mul_coeff,
    natural_coefficient_polynomial_coeff f k]
  by_cases hk:k < f.length-1
  · rw [modular_polynomial_shift_coefficient p hp f r k hk]
  · have hOut:(modularPolynomialShift (p,(f,r))).getD k 0=0 :=
      List.getD_eq_default _ 0 (by rw [modular_polynomial_shift_length];exact Nat.le_of_not_gt hk)
    rw [natural_coefficient_polynomial_coeff,hOut,Nat.cast_zero]
    by_cases he:k=f.length-1
    · subst k
      simp only [hs.2,Nat.cast_one,mul_one,if_neg (by omega:f.length-1≠0),sub_self]
    · have hF:f.getD k 0=0 := List.getD_eq_default f 0 (by omega)
      have hR:r.getD (k-1) 0=0 := List.getD_eq_default r 0 (by omega)
      simp only [hF,hR,Nat.cast_zero,mul_zero,ite_self,sub_zero]
lemma modular_polynomial_shift_remainder (p:ℕ) (hp:p.Prime) (f r:List ℕ)
    (hf:naturalMonicPositiveCheck f=true) (hr:r.length≤f.length-1) :
    naturalCoefficientPolynomial (ZMod p) (modularPolynomialShift (p,(f,r)))=
      (Polynomial.X*naturalCoefficientPolynomial (ZMod p) r)%ₘ
        naturalCoefficientPolynomial (ZMod p) f := by
  letI : Fact p.Prime:=⟨hp⟩
  obtain ⟨hMonic,hDegree,hPos⟩:=natural_coefficient_polynomial_monic (R:=ZMod p) f hf
  have hLess:(naturalCoefficientPolynomial (ZMod p) (modularPolynomialShift (p,(f,r)))).degree<
      (naturalCoefficientPolynomial (ZMod p) f).degree := by
    rw [Polynomial.degree_eq_natDegree hMonic.ne_zero,hDegree]
    apply (Polynomial.degree_lt_iff_coeff_zero _ _).mpr
    intro k hk
    rw [natural_coefficient_polynomial_coeff]
    have hZero:(modularPolynomialShift (p,(f,r))).getD k 0=0 :=
      List.getD_eq_default _ 0 (by rw [modular_polynomial_shift_length];exact hk)
    rw [hZero,Nat.cast_zero]
  have hMod: (naturalCoefficientPolynomial (ZMod p) (modularPolynomialShift (p,(f,r))))%ₘ
      naturalCoefficientPolynomial (ZMod p) f=
        naturalCoefficientPolynomial (ZMod p) (modularPolynomialShift (p,(f,r))) :=
    (Polynomial.modByMonic_eq_self_iff hMonic).mpr hLess
  rw [←hMod,modular_polynomial_shift_identity p hp f r hf hr,Polynomial.sub_modByMonic,
    mul_comm (Polynomial.C _),Polynomial.self_mul_modByMonic hMonic,sub_zero]
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma natural_coefficient_polynomial_nil {R:Type} [CommSemiring R] :
    naturalCoefficientPolynomial R []=0 := by
  simp [naturalCoefficientPolynomial]
lemma natural_coefficient_polynomial_zero_vector {R:Type} [CommSemiring R] (d:ℕ) :
    naturalCoefficientPolynomial R (List.replicate d 0)=0 := by
  apply Polynomial.ext
  intro k
  rw [natural_coefficient_polynomial_coeff,Polynomial.coeff_zero]
  simp [List.getD_eq_getElem?_getD,List.getElem?_getD_replicate_default_eq]
lemma natural_coefficient_polynomial_cons {R:Type} [CommSemiring R] (a:ℕ) (cs:List ℕ) :
    naturalCoefficientPolynomial R (a::cs)=
      Polynomial.C (a:R)+Polynomial.X*naturalCoefficientPolynomial R cs := by
  apply Polynomial.ext
  intro k
  cases k with
  | zero=>simp [natural_coefficient_polynomial_coeff,Polynomial.coeff_X_mul_zero]
  | succ k=>simp [natural_coefficient_polynomial_coeff,Polynomial.coeff_X_mul]
lemma natural_coefficient_polynomial_degree_lt {R:Type} [CommSemiring R]
    (cs:List ℕ) (d:ℕ) (h:cs.length≤d) :
    (naturalCoefficientPolynomial R cs).degree<(d:WithBot ℕ) := by
  apply (Polynomial.degree_lt_iff_coeff_zero _ _).mpr
  intro k hk
  rw [natural_coefficient_polynomial_coeff]
  have hGet:cs.getD k 0=0 := List.getD_eq_default cs 0 (by omega)
  rw [hGet,Nat.cast_zero]
end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma modular_polynomial_multiply_step_residue (p:ℕ) (hp:p.Prime)
    (fs g h r:List ℕ) (a:ℕ) (hf:naturalMonicPositiveCheck fs=true)
    (hh:h.length≤fs.length-1) (hr:r.length≤fs.length-1) :
    let f:=naturalCoefficientPolynomial (ZMod p) fs
    AdjoinRoot.mk f (naturalCoefficientPolynomial (ZMod p)
      (modularPolynomialMultiplyStep (p,(fs,(g,h))) r a))=
      AdjoinRoot.root f*AdjoinRoot.mk f (naturalCoefficientPolynomial (ZMod p) r)+
        AdjoinRoot.mk f (Polynomial.C (a:ZMod p))*
          AdjoinRoot.mk f (naturalCoefficientPolynomial (ZMod p) h) := by
  dsimp only
  rw [modularPolynomialMultiplyStep,modular_polynomial_add_scale_correct p hp fs _ h a
    (by rw [modular_polynomial_shift_length]) hh]
  rw [map_add,map_mul,modular_polynomial_shift_identity p hp fs r hf hr,map_sub,map_mul,
    map_mul,AdjoinRoot.mk_X,AdjoinRoot.mk_self,mul_zero,sub_zero]
lemma modular_polynomial_multiply_residue (p:ℕ) (hp:p.Prime)
    (fs g h:List ℕ) (hf:naturalMonicPositiveCheck fs=true) (hh:h.length≤fs.length-1) :
    let f:=naturalCoefficientPolynomial (ZMod p) fs
    AdjoinRoot.mk f (naturalCoefficientPolynomial (ZMod p) (modularPolynomialMultiply (p,(fs,(g,h)))))=
      AdjoinRoot.mk f (naturalCoefficientPolynomial (ZMod p) g)*
        AdjoinRoot.mk f (naturalCoefficientPolynomial (ZMod p) h) := by
  dsimp only
  induction g with
  | nil=>
    rw [modular_polynomial_multiply_nil,natural_coefficient_polynomial_zero_vector,
      natural_coefficient_polynomial_nil,map_zero,zero_mul]
  | cons a g ih=>
    rw [modular_polynomial_multiply_cons,
      modular_polynomial_multiply_step_residue p hp fs g h _ a hf hh
        (by rw [modular_polynomial_multiply_length]),ih,natural_coefficient_polynomial_cons,
      map_add,map_mul,AdjoinRoot.mk_X]
    ring
end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma natural_coefficient_polynomial_one_vector {R:Type} [CommSemiring R] :
    naturalCoefficientPolynomial R [1]=1 := by
  rw [natural_coefficient_polynomial_cons,natural_coefficient_polynomial_nil]
  simp
lemma modular_polynomial_power_step_residue (p:ℕ) (hp:p.Prime) (fs:List ℕ) (e:ℕ)
    (state:List ℕ × List ℕ) (b:Bool) (hf:naturalMonicPositiveCheck fs=true)
    (hb:state.2.length≤fs.length-1) :
    let f:=naturalCoefficientPolynomial (ZMod p) fs
    AdjoinRoot.mk f (naturalCoefficientPolynomial (ZMod p)
      (modularPolynomialPowerStep (p,(fs,e)) state b).1)=
      AdjoinRoot.mk f (naturalCoefficientPolynomial (ZMod p) state.1)*
        (if b then AdjoinRoot.mk f (naturalCoefficientPolynomial (ZMod p) state.2) else 1) ∧
    AdjoinRoot.mk f (naturalCoefficientPolynomial (ZMod p)
      (modularPolynomialPowerStep (p,(fs,e)) state b).2)=
      AdjoinRoot.mk f (naturalCoefficientPolynomial (ZMod p) state.2)*
        AdjoinRoot.mk f (naturalCoefficientPolynomial (ZMod p) state.2) := by
  have hF:2≤fs.length := by
    have hh:2≤fs.length ∧ fs.getD (fs.length-1) 0=1 := by simpa [naturalMonicPositiveCheck] using hf
    exact hh.1
  have hChoice:(if b then state.2 else [1]).length≤fs.length-1 := by
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.length_cons,List.length_nil]
    · omega
    · exact hb
  have hFirst:=modular_polynomial_multiply_residue p hp fs state.1
    (if b then state.2 else [1]) hf hChoice
  have hSecond:=modular_polynomial_multiply_residue p hp fs state.2 state.2 hf hb
  constructor
  · cases b <;>
      simpa only [modularPolynomialPowerStep,Bool.false_eq_true,ite_false,ite_true,
        natural_coefficient_polynomial_one_vector,map_one] using hFirst
  · exact hSecond
lemma modular_polynomial_power_fold_residue (p:ℕ) (hp:p.Prime) (fs:List ℕ) (e:ℕ)
    (w:Word) (state:List ℕ × List ℕ) (hf:naturalMonicPositiveCheck fs=true)
    (hb:state.2.length≤fs.length-1) :
    let f:=naturalCoefficientPolynomial (ZMod p) fs
    AdjoinRoot.mk f (naturalCoefficientPolynomial (ZMod p)
      (w.foldl (modularPolynomialPowerStep (p,(fs,e))) state).1)=
      AdjoinRoot.mk f (naturalCoefficientPolynomial (ZMod p) state.1)*
        (AdjoinRoot.mk f (naturalCoefficientPolynomial (ZMod p) state.2))^(ofBits w) := by
  dsimp only
  induction w generalizing state with
  | nil=>simp [ofBits]
  | cons b w ih=>
    have hStep:=modular_polynomial_power_step_residue p hp fs e state b hf hb
    dsimp only at hStep
    rw [List.foldl_cons,ih _ (modular_polynomial_power_step_lengths _ _ _).2.le,
      hStep.1,hStep.2]
    cases b with
    | false=>
      simp only [Bool.false_eq_true,ite_false,mul_one,ofBits,List.foldr_cons,Nat.bit_false]
      rw [←pow_two,←pow_mul]
    | true=>
      simp only [ite_true,ofBits,List.foldr_cons,Nat.bit_true]
      rw [←pow_two,←pow_mul,pow_succ]
      ring
end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma modular_polynomial_generator_power_residue (p:ℕ) (hp:p.Prime) (fs:List ℕ) (e:ℕ)
    (hf:naturalMonicPositiveCheck fs=true) :
    let f:=naturalCoefficientPolynomial (ZMod p) fs
    AdjoinRoot.mk f (naturalCoefficientPolynomial (ZMod p)
      (modularPolynomialGeneratorPower (p,(fs,e))))=(AdjoinRoot.root f)^e := by
  have hF:2≤fs.length := by
    have hh:2≤fs.length ∧ fs.getD (fs.length-1) 0=1 := by simpa [naturalMonicPositiveCheck] using hf
    exact hh.1
  have hOne:[1].length≤fs.length-1 := by simp only [List.length_cons,List.length_nil];omega
  have hShift:
      AdjoinRoot.mk (naturalCoefficientPolynomial (ZMod p) fs)
        (naturalCoefficientPolynomial (ZMod p) (modularPolynomialShift (p,(fs,[1]))))=
          AdjoinRoot.root (naturalCoefficientPolynomial (ZMod p) fs) := by
    rw [modular_polynomial_shift_identity p hp fs [1] hf hOne,natural_coefficient_polynomial_one_vector,
      map_sub,map_mul,map_mul,AdjoinRoot.mk_X,map_one,mul_one,AdjoinRoot.mk_self,mul_zero,sub_zero]
  have hFold:=modular_polynomial_power_fold_residue p hp fs e e.bits
    ([1],modularPolynomialShift (p,(fs,[1]))) hf
      (by rw [modular_polynomial_shift_length])
  dsimp only at hFold
  rw [natural_coefficient_polynomial_one_vector,map_one,one_mul,hShift] at hFold
  have hFinal:=modular_polynomial_multiply_residue p hp fs
    (e.bits.foldl (modularPolynomialPowerStep (p,(fs,e)))
      ([1],modularPolynomialShift (p,(fs,[1])))).1 [1] hf hOne
  dsimp only at hFinal
  rw [natural_coefficient_polynomial_one_vector,map_one,mul_one] at hFinal
  change _=_
  exact hFinal.trans (by simpa only [ofBits,Nat.foldr_bit_bits] using hFold)
end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma modular_polynomial_generator_power_remainder (p:ℕ) (hp:p.Prime) (fs:List ℕ) (e:ℕ)
    (hf:naturalMonicPositiveCheck fs=true) :
    naturalCoefficientPolynomial (ZMod p) (modularPolynomialGeneratorPower (p,(fs,e)))=
      Polynomial.X^e%ₘ naturalCoefficientPolynomial (ZMod p) fs := by
  letI : Fact p.Prime:=⟨hp⟩
  obtain ⟨hMonic,hDegree,hPos⟩:=natural_coefficient_polynomial_monic (R:=ZMod p) fs hf
  have hLess:(naturalCoefficientPolynomial (ZMod p) (modularPolynomialGeneratorPower (p,(fs,e)))).degree<
      (naturalCoefficientPolynomial (ZMod p) fs).degree := by
    rw [Polynomial.degree_eq_natDegree hMonic.ne_zero,hDegree]
    exact natural_coefficient_polynomial_degree_lt _ _ (modular_polynomial_generator_power_length _).le
  have hSelf: (naturalCoefficientPolynomial (ZMod p) (modularPolynomialGeneratorPower (p,(fs,e))))%ₘ
      naturalCoefficientPolynomial (ZMod p) fs=
        naturalCoefficientPolynomial (ZMod p) (modularPolynomialGeneratorPower (p,(fs,e))) :=
    (Polynomial.modByMonic_eq_self_iff hMonic).mpr hLess
  have hResidue:=modular_polynomial_generator_power_residue p hp fs e hf
  dsimp only at hResidue
  rw [←AdjoinRoot.mk_X,←map_pow] at hResidue
  have hEq:=congrArg (AdjoinRoot.modByMonicHom hMonic) hResidue
  simpa only [AdjoinRoot.modByMonicHom_mk,hSelf] using hEq
end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma canonical_prime_polynomial_vector (p:ℕ) (hp:p.Prime) (xs:List ℕ)
    (P:Polynomial (ZMod p)) (d:ℕ) (hLength:xs.length=d)
    (hBound:∀a∈xs,a < p) (hPoly:naturalCoefficientPolynomial (ZMod p) xs=P) :
    xs=(List.range d).map (fun i=>(P.coeff i).val) := by
  letI : Fact p.Prime:=⟨hp⟩
  apply List.ext_getElem
  · simpa only [List.length_map,List.length_range] using hLength
  · intro i hi hi'
    have hCoeff:=congrArg (fun Q:Polynomial (ZMod p)=>Q.coeff i) hPoly
    rw [natural_coefficient_polynomial_coeff] at hCoeff
    have hA:xs.getD i 0 < p := by
      apply hBound
      simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
      exact List.getElem_mem hi
    have hValue:xs.getD i 0=(P.coeff i).val := by
      have hh:=congrArg ZMod.val hCoeff
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hA] using hh
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,
      List.getElem_map,List.getElem_range] using hValue
end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma prime_field_generator_power_correct (p:ℕ) (hp:p.Prime) (f:Polynomial (ZMod p))
    (e:ℕ) (hf:f.Monic) (hd:0 < f.natDegree) :
    modularPolynomialGeneratorPower (p,(primeFieldPolynomialCoefficients p f,e))=
      (List.range f.natDegree).map (fun i=>((Polynomial.X^e%ₘ f).coeff i).val) := by
  let fs:=primeFieldPolynomialCoefficients p f
  have hF:fs.length=f.natDegree+1 := by simp [fs,primeFieldPolynomialCoefficients]
  have hValid:=prime_field_polynomial_coefficients_monic p hp f hf hd
  have hPower:=modular_polynomial_generator_power_remainder p hp fs e hValid
  rw [prime_field_polynomial_coefficients_reconstruct p hp f] at hPower
  apply canonical_prime_polynomial_vector p hp _ _ _
  · rw [modular_polynomial_generator_power_length]
    change fs.length-1=f.natDegree
    omega
  · intro a ha
    simpa only [max_eq_right hp.two_le] using modular_polynomial_generator_power_bounded (p,(fs,e)) a ha
  · exact hPower
lemma prime_field_generator_power_proof :
    ∃P:ℕ × (List ℕ × ℕ) → List ℕ,
      ComputableTidilyInPolyTime P
        (encPair encNat (encPair (encList encNat) encNat)) (encList encNat) ∧
      ∀ (p:ℕ) (hp:p.Prime) (f:Polynomial (ZMod p)) (e:ℕ),
        f.Monic → 0 < f.natDegree →
        P (p,((List.range (f.natDegree+1)).map (fun i=>(f.coeff i).val),e))=
          (List.range f.natDegree).map (fun i=>((Polynomial.X^e%ₘ f).coeff i).val) := by
  refine ⟨modularPolynomialGeneratorPower,native_modular_polynomial_generator_power,?_⟩
  intro p hp f e hf hd
  exact prime_field_generator_power_correct p hp f e hf hd
end APSCounting893.Main
end Component_26

open APSCounting893.Main
open Turing.MultiTapeTM
set_option maxHeartbeats 100000
theorem solution :
    ∃P:ℕ × (List ℕ × ℕ) → List ℕ,
      ComputableTidilyInPolyTime P
        (encPair encNat (encPair (encList encNat) encNat)) (encList encNat) ∧
      ∀ (p:ℕ) (hp:p.Prime) (f:Polynomial (ZMod p)) (e:ℕ),
        f.Monic → 0 < f.natDegree →
        P (p,((List.range (f.natDegree+1)).map (fun i=>(f.coeff i).val),e))=
          (List.range f.natDegree).map (fun i=>((Polynomial.X^e%ₘ f).coeff i).val) := by
  exact prime_field_generator_power_proof

