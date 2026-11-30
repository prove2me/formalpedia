-- Prove2me | solution 1 for APSCounting893.Main.normalized_homotopy_evaluation_with_retained_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T00:58:44.920352+00:00
-- url     : https://prove2.me/submissions/93d39f0f-d8bd-4efd-9d99-a25441e80eff

import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Eval.Defs
import Theorems.hex_08.hex_29.Thm_APSCounting893_Main_uniform_rational_formula_with_retained_oracle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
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
end Component_0

section Component_1
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev FormulaDescriptor := ℕ × (ℕ × Word)
def encFormulaDescriptor : FormulaDescriptor ↪ Word := encPair encNat (encPair encNat encBits)
def fixedDescriptorDispatch (m : ℕ) (root : FormulaDescriptor)
    (children : Fin m → List ℕ → FormulaDescriptor) (path : List ℕ) : FormulaDescriptor :=
  if path.isEmpty then root else
    ((List.ofFn (fun i=>children i path.tail))[path.headD 0]?).getD (0,(0,[]))
lemma native_fixedDescriptorDispatch (m : ℕ) (root : FormulaDescriptor)
    (children : Fin m → List ℕ → FormulaDescriptor)
    (hChildren : ∀ i,ComputableTidilyInPolyTime (children i) (encList encNat) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (fixedDescriptorDispatch m root children)
      (encList encNat) encFormulaDescriptor := by
  have hcs:=mapConst (List.finRange m) (fun i _=>(hChildren i).comp (tail (encA:=encNat)))
  have hget:=native_getElem_binary encFormulaDescriptor _ _ _ (0,(0,[])) hcs (headD (encA:=encNat) 0)
  have hval:=optionGetDWithInput hget (const (0,(0,[])))
  have hh:=(listIsEmpty (encA:=encNat)).cond (const root) hval
  exact hh.of_enc_eq (fun path=>by simp only [fixedDescriptorDispatch,List.ofFn_eq_map];rfl)
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def aggregationFormulaDescriptor (N : Word → ℕ) (tag : ℕ)
    (source : Word × ℕ → Word)
    (describe : Word × List ℕ → ℕ × (ℕ × Word)) (q : Word × List ℕ) : ℕ × (ℕ × Word) :=
  if q.2.isEmpty then (tag,(N q.1,[]))
  else if q.2.headD 0 < N q.1 then describe (source (q.1,q.2.headD 0),q.2.tail)
    else (0,(0,[]))
lemma native_aggregationFormulaDescriptor (N : Word → ℕ) (tag : ℕ)
    (source : Word × ℕ → Word)
    (describe : Word × List ℕ → ℕ × (ℕ × Word))
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hDescribe : ComputableTidilyInPolyTime describe
      (encPair encBits (encList encNat)) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (aggregationFormulaDescriptor N tag source describe)
      (encPair encBits (encList encNat)) encFormulaDescriptor := by
  have hx:=fst encBits (encList encNat)
  have hp:=snd encBits (encList encNat)
  have hn:=hN.comp hx
  have hi:=(headD (encA:=encNat) (encL:=encList encNat) 0).comp hp
  have ht:=(tail (encA:=encNat) (encL:=encList encNat)).comp hp
  have hz:=((listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp hp)
  have hRoot:=(const (encMid:=encNat) tag).prod (hn.prod (const (encMid:=encBits) ([] : Word)))
  have hChild:=hDescribe.comp ((hSource.comp (hx.prod hi)).prod ht)
  exact (hz.cond hRoot ((ite_decide (binary_lt' hi hn) hChild
    (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))))).of_enc_eq (fun _=>rfl)
lemma uniform_rational_formula_sum (N : Word → ℕ) (source : Word × ℕ → Word)
    (f : Word → ConstantFreeRationalFormula Word)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.sum (N x) (fun i=>f (source (x,i.val)))) := by
  obtain ⟨describe,hDescribe,hSpec⟩:=hF
  refine ⟨aggregationFormulaDescriptor N 5 source describe,
    (native_aggregationFormulaDescriptor N 5 source describe hN hSource hDescribe.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>
    by_cases h : j < N x
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h,hSpec]
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h]
lemma uniform_rational_formula_prod (N : Word → ℕ) (source : Word × ℕ → Word)
    (f : Word → ConstantFreeRationalFormula Word)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.prod (N x) (fun i=>f (source (x,i.val)))) := by
  obtain ⟨describe,hDescribe,hSpec⟩:=hF
  refine ⟨aggregationFormulaDescriptor N 6 source describe,
    (native_aggregationFormulaDescriptor N 6 source describe hN hSource hDescribe.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>
    by_cases h : j < N x
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h,hSpec]
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h]
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
lemma uniform_rational_formula_one : UniformRationalFormulaFamily (fun _ : Word=>.one) := by
  let describe : Word × List ℕ → FormulaDescriptor:=fun q=>
    if q.2.isEmpty then (2,(0,[])) else (0,(0,[]))
  have hNil:=(listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp (snd encBits (encList encNat))
  refine ⟨describe,(hNil.cond (const (encMid:=encFormulaDescriptor) (2,(0,([] : Word))))
    (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))).computableInPolyTime,?_⟩
  intro x path
  cases path <;> simp [describe,atPath,descriptor,child]
def unaryFormulaDescriptor (tag : ℕ)
    (describe : Word × List ℕ → FormulaDescriptor) (q : Word × List ℕ) : FormulaDescriptor :=
  aggregationFormulaDescriptor (fun _=>1) tag (fun p : Word × ℕ=>p.1) describe q
lemma native_unaryFormulaDescriptor (tag : ℕ) (describe : Word × List ℕ → FormulaDescriptor)
    (hDescribe : ComputableTidilyInPolyTime describe
      (encPair encBits (encList encNat)) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (unaryFormulaDescriptor tag describe)
      (encPair encBits (encList encNat)) encFormulaDescriptor :=
  native_aggregationFormulaDescriptor (fun _=>1) tag (fun p : Word × ℕ=>p.1)
    describe (const 1) (fst encBits encNat) hDescribe
lemma uniform_rational_formula_neg (f : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.neg (f x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨unaryFormulaDescriptor 3 describe,
    (native_unaryFormulaDescriptor 3 describe hd.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,descriptor]
  | cons i path=>
    by_cases hi : i=0
    · subst i
      simpa [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child] using hSpec x path
    · simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child,hi,descriptor,Nat.lt_one_iff]
lemma uniform_rational_formula_inv (f : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.inv (f x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨unaryFormulaDescriptor 4 describe,
    (native_unaryFormulaDescriptor 4 describe hd.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,descriptor]
  | cons i path=>
    by_cases hi : i=0
    · subst i
      simpa [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child] using hSpec x path
    · simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child,hi,descriptor,Nat.lt_one_iff]
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma uniform_rational_formula_native_conditional (flag : Word → Bool)
    (hFlag : ComputableTidilyInPolyTime flag encBits encBool)
    (f g : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) (hG : UniformRationalFormulaFamily g) :
    UniformRationalFormulaFamily (fun x=>if flag x then f x else g x) := by
  obtain ⟨df,hdf,hdf_spec⟩:=hF
  obtain ⟨dg,hdg,hdg_spec⟩:=hG
  refine ⟨fun q=>if flag q.1 then df q else dg q,?_,?_⟩
  · exact ((hFlag.comp (fst encBits (encList encNat))).cond hdf.tidy hdg.tidy).computableInPolyTime
  · intro x path
    by_cases h : flag x=true
    · simp only [h,ite_true,hdf_spec]
    · simp only [if_neg h,hdg_spec]
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma uniform_rational_formula_precompose
    (f : Word → ConstantFreeRationalFormula Word) (g : Word → Word)
    (hF : UniformRationalFormulaFamily f) (hG : ComputableTidilyInPolyTime g encBits encBits) :
    UniformRationalFormulaFamily (fun x=>f (g x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨fun q=>describe (g q.1,q.2),?_,?_⟩
  · exact (hd.tidy.comp ((hG.comp (fst encBits (encList encNat))).prod
      (snd encBits (encList encNat)))).computableInPolyTime
  · intro x path
    exact hSpec (g x) path
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def differenceIndexWord (q : Word × ℕ) : Word:=frame q.1++q.2.bits
lemma native_differenceIndexWord :
    ComputableTidilyInPolyTime differenceIndexWord (encPair encBits encNat) encBits :=
  bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
noncomputable def naturalConstantFormula (N : Word → ℕ) (x : Word) : ConstantFreeRationalFormula Word:=
  .sum (N x) (fun _=>.one)
lemma natural_constant_formula_uniform (N : Word → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat) :
    UniformRationalFormulaFamily (naturalConstantFormula N) :=
  uniform_rational_formula_sum N (fun q : Word × ℕ=>q.1) (fun _=>.one)
    hN (fst encBits encNat) uniform_rational_formula_one
lemma natural_constant_formula_value (N : Word → ℕ) (x : Word) (values : Word → ℚ) :
    (naturalConstantFormula N x).eval values=(N x : ℚ) := by
  simp [naturalConstantFormula,eval]
lemma natural_constant_formula_depth (N : Word → ℕ) (x : Word) :
    (naturalConstantFormula N x).depth ≤ 1 := by
  simp [naturalConstantFormula,ConstantFreeRationalFormula.depth]
noncomputable def integerDifferenceBranch (u v : Word → ℕ) (z : Word) :
    ConstantFreeRationalFormula Word :=
  if ofBits (dropFrame z)=0 then naturalConstantFormula u (unframe z)
  else .neg (naturalConstantFormula v (unframe z))
noncomputable def integerDifferenceFormula (u v : Word → ℕ) (x : Word) :
    ConstantFreeRationalFormula Word :=
  .sum 2 (fun q=>integerDifferenceBranch u v (differenceIndexWord (x,q.val)))
lemma integer_difference_formula_uniform (u v : Word → ℕ)
    (hu : ComputableTidilyInPolyTime u encBits encNat)
    (hv : ComputableTidilyInPolyTime v encBits encNat) :
    UniformRationalFormulaFamily (integerDifferenceFormula u v) := by
  have hLeft:=natural_constant_formula_uniform (fun z=>u (unframe z))
    (hu.comp ComputableTidilyInPolyTime.unframe)
  have hRight:=uniform_rational_formula_neg (fun z=>naturalConstantFormula v (unframe z))
    (natural_constant_formula_uniform (fun z=>v (unframe z)) (hv.comp ComputableTidilyInPolyTime.unframe))
  have hBranch:=uniform_rational_formula_native_conditional
    (fun z=>decide (ofBits (dropFrame z)=0))
    (decide_eq' (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame) (const 0)) _ _ hLeft hRight
  have hBranch' : UniformRationalFormulaFamily (integerDifferenceBranch u v) := by
    change UniformRationalFormulaFamily (fun z=>if ofBits (dropFrame z)=0 then
      naturalConstantFormula u (unframe z) else .neg (naturalConstantFormula v (unframe z)))
    simpa only [decide_eq_true_eq,naturalConstantFormula] using hBranch
  exact uniform_rational_formula_sum (fun _ : Word=>2) differenceIndexWord
    (integerDifferenceBranch u v) (const 2) native_differenceIndexWord hBranch' 
lemma integer_difference_formula_value (u v : Word → ℕ) (x : Word) (values : Word → ℚ) :
    (integerDifferenceFormula u v x).eval values=(u x : ℚ)-(v x : ℚ) := by
  simp only [integerDifferenceFormula,eval,Fin.sum_univ_two,Fin.val_zero,Fin.val_one]
  have h0 : integerDifferenceBranch u v (differenceIndexWord (x,0))=naturalConstantFormula u x := by
    simp only [integerDifferenceBranch,differenceIndexWord,dropFrame_frame_append,
      unframe_frame_append,ofBits,Nat.foldr_bit_bits,ite_true]
  have h1 : integerDifferenceBranch u v (differenceIndexWord (x,1))=
      .neg (naturalConstantFormula v x) := by
    simp only [integerDifferenceBranch,differenceIndexWord,dropFrame_frame_append,
      unframe_frame_append,ofBits,Nat.foldr_bit_bits,Nat.one_ne_zero,ite_false]
  rw [h0,h1]
  simp only [eval,natural_constant_formula_value,sub_eq_add_neg]
lemma integer_difference_formula_depth (u v : Word → ℕ) (x : Word) :
    (integerDifferenceFormula u v x).depth ≤ 3 := by
  change (Finset.univ.sup (fun q : Fin 2=>
    (integerDifferenceBranch u v (differenceIndexWord (x,q.val))).depth))+1 ≤ 3
  apply Nat.add_le_add_right (Finset.sup_le _) 1
  intro q hq
  dsimp only [integerDifferenceBranch]
  split_ifs
  · exact (natural_constant_formula_depth _ _).trans (by omega)
  · exact Nat.add_le_add_right (natural_constant_formula_depth _ _) 1
noncomputable def differenceProductFormula (N : Word → ℕ) (u v : Word × ℕ → ℕ)
    (x : Word) : ConstantFreeRationalFormula Word :=
  .prod (N x) (fun q=>integerDifferenceFormula
    (fun z=>u (unframe z,ofBits (dropFrame z)))
    (fun z=>v (unframe z,ofBits (dropFrame z))) (differenceIndexWord (x,q.val)))
lemma difference_product_formula_uniform (N : Word → ℕ) (u v : Word × ℕ → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hu : ComputableTidilyInPolyTime u (encPair encBits encNat) encNat)
    (hv : ComputableTidilyInPolyTime v (encPair encBits encNat) encNat) :
    UniformRationalFormulaFamily (differenceProductFormula N u v) := by
  have hInput:=ComputableTidilyInPolyTime.unframe.prod
    (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame)
  exact uniform_rational_formula_prod N differenceIndexWord _ hN native_differenceIndexWord
    (integer_difference_formula_uniform _ _ (hu.comp hInput) (hv.comp hInput))
lemma difference_product_formula_value (N : Word → ℕ) (u v : Word × ℕ → ℕ)
    (x : Word) (values : Word → ℚ) :
    (differenceProductFormula N u v x).eval values=
      ∏ q : Fin (N x),((u (x,q.val) : ℚ)-(v (x,q.val) : ℚ)) := by
  simp only [differenceProductFormula,eval,integer_difference_formula_value,differenceIndexWord,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
lemma difference_product_formula_depth (N : Word → ℕ) (u v : Word × ℕ → ℕ) (x : Word) :
    (differenceProductFormula N u v x).depth ≤ 4 := by
  change (Finset.univ.sup (fun q : Fin (N x)=>
    (integerDifferenceFormula _ _ (differenceIndexWord (x,q.val))).depth))+1 ≤ 4
  exact Nat.add_le_add_right (Finset.sup_le (fun q hq=>integer_difference_formula_depth _ _ _)) 1
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def binaryRationalBranch
    (f g : Word → ConstantFreeRationalFormula Word) (z : Word) :
    ConstantFreeRationalFormula Word :=
  if ofBits (dropFrame z)=0 then f (unframe z) else g (unframe z)
noncomputable def binaryRationalFormula (prod : Bool)
    (f g : Word → ConstantFreeRationalFormula Word) (x : Word) :
    ConstantFreeRationalFormula Word :=
  if prod then .prod 2 (fun i=>binaryRationalBranch f g (differenceIndexWord (x,i.val)))
  else .sum 2 (fun i=>binaryRationalBranch f g (differenceIndexWord (x,i.val)))
lemma binary_rational_formula_uniform (prod : Bool)
    (f g : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) (hG : UniformRationalFormulaFamily g) :
    UniformRationalFormulaFamily (binaryRationalFormula prod f g) := by
  have hb:=uniform_rational_formula_native_conditional
    (fun z=>decide (ofBits (dropFrame z)=0))
    (decide_eq' (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame) (const 0)) _ _
    (uniform_rational_formula_precompose _ unframe hF ComputableTidilyInPolyTime.unframe)
    (uniform_rational_formula_precompose _ unframe hG ComputableTidilyInPolyTime.unframe)
  have hb' : UniformRationalFormulaFamily (binaryRationalBranch f g) := by
    change UniformRationalFormulaFamily (fun z=>if ofBits (dropFrame z)=0 then f (unframe z) else g (unframe z))
    simpa only [decide_eq_true_eq] using hb
  cases prod
  · exact uniform_rational_formula_sum (fun _ : Word=>2) differenceIndexWord _
      (const 2) native_differenceIndexWord hb'
  · exact uniform_rational_formula_prod (fun _ : Word=>2) differenceIndexWord _
      (const 2) native_differenceIndexWord hb'
lemma binary_rational_branch_zero (f g : Word → ConstantFreeRationalFormula Word) (x : Word) :
    binaryRationalBranch f g (differenceIndexWord (x,0))=f x := by
  simp only [binaryRationalBranch,differenceIndexWord,unframe_frame_append,dropFrame_frame_append,
    ofBits,Nat.foldr_bit_bits,ite_true]
lemma binary_rational_branch_one (f g : Word → ConstantFreeRationalFormula Word) (x : Word) :
    binaryRationalBranch f g (differenceIndexWord (x,1))=g x := by
  simp only [binaryRationalBranch,differenceIndexWord,unframe_frame_append,dropFrame_frame_append,
    ofBits,Nat.foldr_bit_bits,Nat.one_ne_zero,ite_false]
lemma binary_rational_formula_add_value (f g : Word → ConstantFreeRationalFormula Word)
    (x : Word) (v : Word → ℚ) :
    (binaryRationalFormula false f g x).eval v=(f x).eval v+(g x).eval v := by
  simp only [binaryRationalFormula,Bool.false_eq_true,ite_false,eval,Fin.sum_univ_two,
    Fin.val_zero,Fin.val_one,binary_rational_branch_zero,binary_rational_branch_one]
lemma binary_rational_formula_mul_value (f g : Word → ConstantFreeRationalFormula Word)
    (x : Word) (v : Word → ℚ) :
    (binaryRationalFormula true f g x).eval v=(f x).eval v*(g x).eval v := by
  simp only [binaryRationalFormula,ite_true,eval,Fin.prod_univ_two,
    Fin.val_zero,Fin.val_one,binary_rational_branch_zero,binary_rational_branch_one]
lemma binary_rational_formula_depth (prod : Bool) (f g : Word → ConstantFreeRationalFormula Word)
    (D : ℕ) (hf : ∀ x,(f x).depth ≤ D) (hg : ∀ x,(g x).depth ≤ D) (x : Word) :
    (binaryRationalFormula prod f g x).depth ≤ D+1 := by
  have hBranch : ∀ z,(binaryRationalBranch f g z).depth ≤ D := by
    intro z
    dsimp only [binaryRationalBranch]
    split_ifs
    · exact hf _
    · exact hg _
  have hh : Finset.univ.sup (fun i : Fin 2=>
      (binaryRationalBranch f g (differenceIndexWord (x,i.val))).depth)+1 ≤ D+1 :=
    Nat.add_le_add_right (Finset.sup_le (fun i hi=>hBranch _)) 1
  cases prod <;> exact hh
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def nativeInputFormulaDescriptor (source : Word → Word) (q : Word × List ℕ) : FormulaDescriptor :=
  if q.2.isEmpty then (1,(0,source q.1)) else (0,(0,[]))
lemma uniform_native_input_formula (source : Word → Word)
    (hSource : ComputableTidilyInPolyTime source encBits encBits) :
    UniformRationalFormulaFamily (fun x=>.input (source x)) := by
  have hx:=fst encBits (encList encNat)
  have hp:=snd encBits (encList encNat)
  have hNil:=(listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp hp
  have hRoot:=(const (encMid:=encNat) 1).prod
    ((const (encMid:=encNat) 0).prod (hSource.comp hx))
  have hDesc:=hNil.cond hRoot (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))
  refine ⟨nativeInputFormulaDescriptor source,hDesc.computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>simp [nativeInputFormulaDescriptor,atPath,child,descriptor]
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula

noncomputable def homotopyComplementFormula (time : Word → Word) :
    Word → ConstantFreeRationalFormula Word :=
  binaryRationalFormula false (fun _=>.one) (fun x=>.neg (.input (time x)))
noncomputable def homotopyEvaluationFormula (g f time : Word → Word) :
    Word → ConstantFreeRationalFormula Word :=
  binaryRationalFormula false
    (binaryRationalFormula true (homotopyComplementFormula time) (fun x=>.input (g x)))
    (binaryRationalFormula true (fun x=>.input (time x)) (fun x=>.input (f x)))
lemma homotopy_evaluation_formula_uniform (g f time : Word → Word)
    (hg : ComputableTidilyInPolyTime g encBits encBits)
    (hf : ComputableTidilyInPolyTime f encBits encBits)
    (ht : ComputableTidilyInPolyTime time encBits encBits) :
    UniformRationalFormulaFamily (homotopyEvaluationFormula g f time) := by
  have hT:=uniform_native_input_formula time ht
  have hC:=binary_rational_formula_uniform false _ _ uniform_rational_formula_one
    (uniform_rational_formula_neg _ hT)
  exact binary_rational_formula_uniform false _ _
    (binary_rational_formula_uniform true _ _ hC (uniform_native_input_formula g hg))
    (binary_rational_formula_uniform true _ _ hT (uniform_native_input_formula f hf))
lemma homotopy_evaluation_formula_value (g f time : Word → Word)
    (x : Word) (v : Word → ℚ) :
    (homotopyEvaluationFormula g f time x).eval v=
      (1-v (time x))*v (g x)+v (time x)*v (f x) := by
  simp only [homotopyEvaluationFormula,homotopyComplementFormula,binary_rational_formula_add_value,
    binary_rational_formula_mul_value,eval,sub_eq_add_neg]
lemma homotopy_evaluation_formula_depth (g f time : Word → Word) (x : Word) :
    (homotopyEvaluationFormula g f time x).depth ≤ 4 := by
  have hInput (q : Word → Word) : ∀ z,(.input (q z) : ConstantFreeRationalFormula Word).depth ≤ 2 :=
    fun _=>by simp [depth]
  have hC : ∀ z,(homotopyComplementFormula time z).depth ≤ 2 :=
    binary_rational_formula_depth false _ _ 1 (fun _=>by simp [depth]) (fun _=>by simp [depth])
  apply binary_rational_formula_depth false _ _ 3
  · exact binary_rational_formula_depth true _ _ 2 hC (hInput g)
  · exact binary_rational_formula_depth true _ _ 2 (hInput time) (hInput f)

def homotopyIndexedNode (source : Word × ℕ → Word) (u : Word) : Word :=
  source (unframe u,ofBits (dropFrame u))
lemma native_homotopyIndexedNode (source : Word × ℕ → Word)
    (hs : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits) :
    ComputableTidilyInPolyTime (homotopyIndexedNode source) encBits encBits :=
  hs.comp (ComputableTidilyInPolyTime.unframe.prod (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame))
noncomputable def normalizedHomotopyTerm (inverse g f : Word × ℕ → Word) (time : Word → Word) :
    Word → ConstantFreeRationalFormula Word :=
  binaryRationalFormula true (fun u=>.input (homotopyIndexedNode inverse u))
    (homotopyEvaluationFormula (homotopyIndexedNode g) (homotopyIndexedNode f) (fun u=>time (unframe u)))
noncomputable def normalizedHomotopyEvaluationFormula (n : Word → ℕ)
    (inverse g f : Word × ℕ → Word) (time : Word → Word) (x : Word) :
    ConstantFreeRationalFormula Word :=
  .sum (n x) (fun i=>normalizedHomotopyTerm inverse g f time (differenceIndexWord (x,i.val)))
lemma normalized_homotopy_evaluation_formula_uniform (n : Word → ℕ)
    (inverse g f : Word × ℕ → Word) (time : Word → Word)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hi : ComputableTidilyInPolyTime inverse (encPair encBits encNat) encBits)
    (hg : ComputableTidilyInPolyTime g (encPair encBits encNat) encBits)
    (hf : ComputableTidilyInPolyTime f (encPair encBits encNat) encBits)
    (ht : ComputableTidilyInPolyTime time encBits encBits) :
    UniformRationalFormulaFamily (normalizedHomotopyEvaluationFormula n inverse g f time) := by
  apply uniform_rational_formula_sum n differenceIndexWord _ hn native_differenceIndexWord
  exact binary_rational_formula_uniform true _ _
    (uniform_native_input_formula _ (native_homotopyIndexedNode inverse hi))
    (homotopy_evaluation_formula_uniform _ _ _
      (native_homotopyIndexedNode g hg) (native_homotopyIndexedNode f hf)
      (ht.comp ComputableTidilyInPolyTime.unframe))
lemma normalized_homotopy_evaluation_formula_depth (n : Word → ℕ)
    (inverse g f : Word × ℕ → Word) (time : Word → Word) (x : Word) :
    (normalizedHomotopyEvaluationFormula n inverse g f time x).depth ≤ 6 := by
  change Finset.univ.sup (fun i : Fin (n x)=>
    (normalizedHomotopyTerm inverse g f time (differenceIndexWord (x,i.val))).depth)+1 ≤ 6
  apply Nat.add_le_add_right (Finset.sup_le _) 1
  intro i hi
  unfold normalizedHomotopyTerm
  exact binary_rational_formula_depth true _ _ 4 (fun _=>by simp [depth])
    (homotopy_evaluation_formula_depth _ _ _) _
lemma normalized_homotopy_evaluation_formula_value (n : Word → ℕ)
    (inverse g f : Word × ℕ → Word) (time : Word → Word) (x : Word) (v : Word → ℚ) :
    (normalizedHomotopyEvaluationFormula n inverse g f time x).eval v=
      ∑ i : Fin (n x),v (inverse (x,i.val))*
        ((1-v (time x))*v (g (x,i.val))+v (time x)*v (f (x,i.val))) := by
  simp only [normalizedHomotopyEvaluationFormula,eval,normalizedHomotopyTerm,
    binary_rational_formula_mul_value,homotopy_evaluation_formula_value,homotopyIndexedNode,
    differenceIndexWord,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
namespace APSCounting893.Main
lemma eval₂_shiftPolynomial {R S σ : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (r : σ → R) (x : σ → S) (p : MvPolynomial σ R) :
    MvPolynomial.eval₂ f x (shiftPolynomial r p)=
      MvPolynomial.eval₂ f (fun j=>x j+f (r j)) p := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [shiftPolynomial]
  | add p q hp hq=>simpa only [shiftPolynomial,map_add,MvPolynomial.eval₂_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>
    simpa [shiftPolynomial,map_mul] using congrArg (fun a=>a*(x j+f (r j))) hp
lemma normalized_homotopy_point_evaluation {R : Type} [CommRing R] {n : ℕ}
    (G F : Fin n → MvPolynomial (Fin n) R) (r z : Fin n → R)
    (B : Matrix (Fin n) (Fin n) R) (i : Fin n) (t : R) :
    let H : Fin n → MvPolynomial (Fin n) (Polynomial R):=fun j=>
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G j)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j)
    let Q:=shiftScalePolynomialSystem H (fun j=>Polynomial.C (r j))
      (Matrix.of (fun a b=>Polynomial.C (B a b)))
    MvPolynomial.eval₂ (Polynomial.evalRingHom t) z (Q i)=
      ∑ j : Fin n,B i j*((1-t)*MvPolynomial.eval (fun k=>z k+r k) (G j)+
        t*MvPolynomial.eval (fun k=>z k+r k) (F j)) := by
  classical
  dsimp only
  simp only [shiftScalePolynomialSystem,MvPolynomial.eval₂_sum,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C,
    Matrix.of_apply,Polynomial.coe_evalRingHom,Polynomial.eval_C,eval₂_shiftPolynomial]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  have hComp : (Polynomial.evalRingHom t).comp (Polynomial.C : R →+* Polynomial R)=RingHom.id R := by
    ext a
    simp
  simp only [MvPolynomial.eval₂_add,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_sub,MvPolynomial.eval₂_one,MvPolynomial.eval₂_C,
    Polynomial.coe_evalRingHom,Polynomial.eval_X,MvPolynomial.eval₂_map,hComp,MvPolynomial.eval₂_id]
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_rationalNodeMagnitude : ComputableTidilyInPolyTime rationalNodeMagnitude encBits encBits :=
  bitsAppend (const [false,false]) (id' (encIn:=encBits))
lemma native_rationalNodeSign : ComputableTidilyInPolyTime rationalNodeSign encBits encBits :=
  bitsAppend (const [false,true,false]) (id' (encIn:=encBits))
lemma native_rationalNodeDenominator : ComputableTidilyInPolyTime rationalNodeDenominator encBits encBits :=
  bitsAppend (const [false,true,true]) (id' (encIn:=encBits))
lemma native_rationalNodePayload : ComputableTidilyInPolyTime rationalNodePayload encBits encBits :=
  ((headD (encA:=encBool) (encL:=encBits) false).comp bitsTail).cond
    (bitsTail.comp (bitsTail.comp bitsTail)) (bitsTail.comp bitsTail)
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode : ComputableTidilyInPolyTime (fun p : Word × List ℕ=>formulaNodeCode p.1 p.2) (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma normalized_homotopy_evaluation_with_retained_oracle_proof
    (F n : Word → ℕ) (inverse initial target : Word × ℕ → Word) (time : Word → Word)
    (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hInverse : ComputableTidilyInPolyTime inverse (encPair encBits encNat) encBits)
    (hInitial : ComputableTidilyInPolyTime initial (encPair encBits encNat) encBits)
    (hTarget : ComputableTidilyInPolyTime target (encPair encBits encNat) encBits)
    (hTime : ComputableTidilyInPolyTime time encBits encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+26638) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 8 true++x)=F x) ∧
      ∀ (x : Word) (U V : Fin (n x) → MvPolynomial (Fin (n x)) ℚ)
        (r z : Fin (n x) → ℚ) (B : Matrix (Fin (n x)) (Fin (n x)) ℚ)
        (i : Fin (n x)) (t : ℚ),
        (∀ k : Fin (n x),rationalNodeValue F (inverse (x,k.val))=B i k) →
        (∀ k : Fin (n x),rationalNodeValue F (initial (x,k.val))=
          MvPolynomial.eval (fun l=>z l+r l) (U k)) →
        (∀ k : Fin (n x),rationalNodeValue F (target (x,k.val))=
          MvPolynomial.eval (fun l=>z l+r l) (V k)) →
        rationalNodeValue F (time x)=t →
        let H : Fin (n x) → MvPolynomial (Fin (n x)) (Polynomial ℚ):=fun k=>
          (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (U k)+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k)
        let Q:=shiftScalePolynomialSystem H (fun k=>Polynomial.C (r k))
          (Matrix.of (fun a b=>Polynomial.C (B a b)))
        rationalNodeValue G (formulaNodeCode x [])=
          MvPolynomial.eval₂ (Polynomial.evalRingHom t) z (Q i) := by
  let mag : Word × Word → Word:=fun p=>rationalNodeMagnitude p.2
  let sign : Word × Word → Word:=fun p=>rationalNodeSign p.2
  let den : Word × Word → Word:=fun p=>rationalNodeDenominator p.2
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hCarry,hValue⟩:=
    uniform_rational_formula_with_retained_oracle F
      (normalizedHomotopyEvaluationFormula n inverse initial target time)
      mag sign den 6 j c h hBits hHeight (fun x i=>hPositive i)
      (native_rationalNodeMagnitude.comp (snd encBits encBits))
      (native_rationalNodeSign.comp (snd encBits encBits))
      (native_rationalNodeDenominator.comp (snd encBits encBits))
      (normalized_homotopy_evaluation_formula_uniform n inverse initial target time
        hn hInverse hInitial hTarget hTime)
      (normalized_homotopy_evaluation_formula_depth n inverse initial target time)
  refine ⟨G,C,D,?_,hGHeight,hGPos,hCarry,?_⟩
  · have hLevel : j+4+4439*6=j+26638:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x U V r z B i t hInv hInit hTar hT
    have hv:=hValue x
    change rationalNodeValue G (formulaNodeCode x [])=_ at hv
    rw [hv,normalized_homotopy_evaluation_formula_value]
    change (∑ k : Fin (n x),rationalNodeValue F (inverse (x,k.val))*
      ((1-rationalNodeValue F (time x))*rationalNodeValue F (initial (x,k.val))+
        rationalNodeValue F (time x)*rationalNodeValue F (target (x,k.val))))=_
    have hActual:=normalized_homotopy_point_evaluation U V r z B i t
    dsimp only at hActual ⊢
    rw [hActual]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hInv,hInit,hTar,hT]
end APSCounting893.Main
end Component_13

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F n : Word → ℕ) (inverse initial target : Word × ℕ → Word) (time : Word → Word)
    (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hInverse : ComputableTidilyInPolyTime inverse (encPair encBits encNat) encBits)
    (hInitial : ComputableTidilyInPolyTime initial (encPair encBits encNat) encBits)
    (hTarget : ComputableTidilyInPolyTime target (encPair encBits encNat) encBits)
    (hTime : ComputableTidilyInPolyTime time encBits encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+26638) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 8 true++x)=F x) ∧
      ∀ (x : Word) (U V : Fin (n x) → MvPolynomial (Fin (n x)) ℚ)
        (r z : Fin (n x) → ℚ) (B : Matrix (Fin (n x)) (Fin (n x)) ℚ)
        (i : Fin (n x)) (t : ℚ),
        (∀ k : Fin (n x),rationalNodeValue F (inverse (x,k.val))=B i k) →
        (∀ k : Fin (n x),rationalNodeValue F (initial (x,k.val))=
          MvPolynomial.eval (fun l=>z l+r l) (U k)) →
        (∀ k : Fin (n x),rationalNodeValue F (target (x,k.val))=
          MvPolynomial.eval (fun l=>z l+r l) (V k)) →
        rationalNodeValue F (time x)=t →
        let H : Fin (n x) → MvPolynomial (Fin (n x)) (Polynomial ℚ):=fun k=>
          (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (U k)+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k)
        let Q:=shiftScalePolynomialSystem H (fun k=>Polynomial.C (r k))
          (Matrix.of (fun a b=>Polynomial.C (B a b)))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval₂ (Polynomial.evalRingHom t) z (Q i) := by
  exact normalized_homotopy_evaluation_with_retained_oracle_proof F n inverse initial target time j c h hBits hHeight hPositive hn hInverse hInitial hTarget hTime
