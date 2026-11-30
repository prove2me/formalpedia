-- Prove2me | solution 1 for APSCounting893.Main.initial_jacobian_inverse_entry_access_with_retained_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T00:29:03.477261+00:00
-- url     : https://prove2.me/submissions/79529d96-e5b1-4beb-aff1-803f57985517

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Theorems.hex_df.hex_8b.Thm_APSCounting893_Main_initial_system_jacobian_inverse_entry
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
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def differenceQuotientBranch (N : Word → ℕ) (u v : Word × ℕ → ℕ)
    (source : Word → Word) (z : Word) : ConstantFreeRationalFormula Word :=
  if ofBits (dropFrame z)=0 then .input (source (unframe z))
  else .inv (differenceProductFormula N u v (unframe z))
noncomputable def differenceProductQuotientFormula (N : Word → ℕ) (u v : Word × ℕ → ℕ)
    (source : Word → Word) (x : Word) : ConstantFreeRationalFormula Word :=
  .prod 2 (fun q=>differenceQuotientBranch N u v source (differenceIndexWord (x,q.val)))
lemma difference_product_quotient_formula_uniform (N : Word → ℕ) (u v : Word × ℕ → ℕ)
    (source : Word → Word)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hu : ComputableTidilyInPolyTime u (encPair encBits encNat) encNat)
    (hv : ComputableTidilyInPolyTime v (encPair encBits encNat) encNat)
    (hSource : ComputableTidilyInPolyTime source encBits encBits) :
    UniformRationalFormulaFamily (differenceProductQuotientFormula N u v source) := by
  have hLeft:=uniform_native_input_formula (fun z=>source (unframe z))
    (hSource.comp ComputableTidilyInPolyTime.unframe)
  have hRight:=uniform_rational_formula_inv _
    (uniform_rational_formula_precompose _ _
      (difference_product_formula_uniform N u v hN hu hv) ComputableTidilyInPolyTime.unframe)
  have hBranch:=uniform_rational_formula_native_conditional
    (fun z=>decide (ofBits (dropFrame z)=0))
    (decide_eq' (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame) (const 0)) _ _ hLeft hRight
  have hBranch' : UniformRationalFormulaFamily (differenceQuotientBranch N u v source) := by
    change UniformRationalFormulaFamily (fun z=>if ofBits (dropFrame z)=0 then
      .input (source (unframe z)) else .inv (differenceProductFormula N u v (unframe z)))
    simpa only [decide_eq_true_eq] using hBranch
  exact uniform_rational_formula_prod (fun _ : Word=>2) differenceIndexWord _
    (const 2) native_differenceIndexWord hBranch'
lemma difference_product_quotient_formula_value (N : Word → ℕ) (u v : Word × ℕ → ℕ)
    (source : Word → Word) (x : Word) (values : Word → ℚ) :
    (differenceProductQuotientFormula N u v source x).eval values=
      values (source x)/(∏ q : Fin (N x),((u (x,q.val) : ℚ)-(v (x,q.val) : ℚ))) := by
  simp only [differenceProductQuotientFormula,eval,Fin.prod_univ_two,Fin.val_zero,Fin.val_one]
  have h0 : differenceQuotientBranch N u v source (differenceIndexWord (x,0))=
      .input (source x) := by
    simp only [differenceQuotientBranch,differenceIndexWord,dropFrame_frame_append,
      unframe_frame_append,ofBits,Nat.foldr_bit_bits,ite_true]
  have h1 : differenceQuotientBranch N u v source (differenceIndexWord (x,1))=
      .inv (differenceProductFormula N u v x) := by
    simp only [differenceQuotientBranch,differenceIndexWord,dropFrame_frame_append,
      unframe_frame_append,ofBits,Nat.foldr_bit_bits,Nat.one_ne_zero,ite_false]
  rw [h0,h1]
  simp only [eval,difference_product_formula_value,div_eq_mul_inv]
lemma difference_product_quotient_formula_depth (N : Word → ℕ) (u v : Word × ℕ → ℕ)
    (source : Word → Word) (x : Word) :
    (differenceProductQuotientFormula N u v source x).depth ≤ 6 := by
  change (Finset.univ.sup (fun q : Fin 2=>
    (differenceQuotientBranch N u v source (differenceIndexWord (x,q.val))).depth))+1 ≤ 6
  apply Nat.add_le_add_right (Finset.sup_le _) 1
  intro q hq
  dsimp only [differenceQuotientBranch]
  split_ifs
  · change 0 ≤ 5
    omega
  · exact Nat.add_le_add_right (difference_product_formula_depth _ _ _ _) 1
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_rationalNodeMagnitude : ComputableTidilyInPolyTime rationalNodeMagnitude encBits encBits :=
  bitsAppend (const [false,false]) (id' (encIn:=encBits))
lemma native_rationalNodeSign : ComputableTidilyInPolyTime rationalNodeSign encBits encBits :=
  bitsAppend (const [false,true,false]) (id' (encIn:=encBits))
lemma native_rationalNodeDenominator : ComputableTidilyInPolyTime rationalNodeDenominator encBits encBits :=
  bitsAppend (const [false,true,true]) (id' (encIn:=encBits))
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma difference_product_quotient_with_retained_oracle
    (F N : Word → ℕ) (u v : Word × ℕ → ℕ) (source : Word → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hu : ComputableTidilyInPolyTime u (encPair encBits encNat) encNat)
    (hv : ComputableTidilyInPolyTime v (encPair encBits encNat) encNat)
    (hSource : ComputableTidilyInPolyTime source encBits encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+26638) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 8 true++x)=F x) ∧
      ∀ x,rationalNodeValue G (formulaNodeCode x [])=
        rationalNodeValue F (source x)/(∏ q : Fin (N x),((u (x,q.val) : ℚ)-(v (x,q.val) : ℚ))) := by
  let mag : Word × Word → Word:=fun p=>rationalNodeMagnitude p.2
  let sign : Word × Word → Word:=fun p=>rationalNodeSign p.2
  let den : Word × Word → Word:=fun p=>rationalNodeDenominator p.2
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hCarry,hValue⟩:=
    uniform_rational_formula_with_retained_oracle F (differenceProductQuotientFormula N u v source)
      mag sign den 6 j c d hBits hHeight (fun x i=>hPositive i)
      (native_rationalNodeMagnitude.comp (snd encBits encBits))
      (native_rationalNodeSign.comp (snd encBits encBits))
      (native_rationalNodeDenominator.comp (snd encBits encBits))
      (difference_product_quotient_formula_uniform N u v source hN hu hv hSource)
      (difference_product_quotient_formula_depth N u v source)
  refine ⟨G,C,D,?_,hGHeight,hGPos,hCarry,?_⟩
  · have hLevel : j+4+4439*6=j+26638:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    have h:=hValue x
    change rationalNodeValue G (formulaNodeCode x [])=_ at h
    rw [h,difference_product_quotient_formula_value]
    rfl
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma initial_jacobian_inverse_entry_access_with_retained_oracle_proof
    (F N : Word → ℕ) (u v : Word × ℕ → ℕ) (source : Word → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hu : ComputableTidilyInPolyTime u (encPair encBits encNat) encNat)
    (hv : ComputableTidilyInPolyTime v (encPair encBits encNat) encNat)
    (hSource : ComputableTidilyInPolyTime source encBits encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+26638) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 8 true++x)=F x) ∧
      ∀ (x : Word) {n : ℕ} (A : Fin n → Finset ℚ)
        (hA : ∀ i k,i≠k → Disjoint (A i) (A k))
        (r : Fin n → ℚ) (hr : ∀ i,r i∈A i) (i k : Fin n),
        rationalNodeValue F (source x)=
          (∏ l∈Finset.univ.erase k,(Polynomial.X-Polynomial.C (r l))).coeff i.val →
        (∏ q : Fin (N x),((u (x,q.val) : ℚ)-(v (x,q.val) : ℚ)))=
          (∏ l∈Finset.univ.erase k,(r k-r l))*
            ∏ z∈(A k).erase (r k),∏ l : Fin n,(z-r l) →
        let J : Matrix (Fin n) (Fin n) ℚ:=Matrix.of (fun a b=>
          MvPolynomial.eval (initialRootCoordinates r)
            (MvPolynomial.pderiv b (initialAffineSystemEquation (A a))))
        rationalNodeValue G (formulaNodeCode x [])=J⁻¹ i k := by
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hCarry,hValue⟩:=
    difference_product_quotient_with_retained_oracle F N u v source j c d
      hBits hHeight hPositive hN hu hv hSource
  refine ⟨G,C,D,hG,hGHeight,hGPos,hCarry,?_⟩
  intro x n A hA r hr i k hNumerator hDenominator
  rw [hValue,hNumerator,hDenominator]
  exact (initial_system_jacobian_inverse_entry A hA r hr i k).symm
end APSCounting893.Main
end Component_12

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F N : Word → ℕ) (u v : Word × ℕ → ℕ) (source : Word → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hu : ComputableTidilyInPolyTime u (encPair encBits encNat) encNat)
    (hv : ComputableTidilyInPolyTime v (encPair encBits encNat) encNat)
    (hSource : ComputableTidilyInPolyTime source encBits encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+26638) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 8 true++x)=F x) ∧
      ∀ (x : Word) {n : ℕ} (A : Fin n → Finset ℚ)
        (hA : ∀ i k,i≠k → Disjoint (A i) (A k))
        (r : Fin n → ℚ) (hr : ∀ i,r i∈A i) (i k : Fin n),
        rationalNodeValue F (source x)=
          (∏ l∈Finset.univ.erase k,(Polynomial.X-Polynomial.C (r l))).coeff i.val →
        (∏ q : Fin (N x),((u (x,q.val) : ℚ)-(v (x,q.val) : ℚ)))=
          (∏ l∈Finset.univ.erase k,(r k-r l))*
            ∏ z∈(A k).erase (r k),∏ l : Fin n,(z-r l) →
        let J : Matrix (Fin n) (Fin n) ℚ:=Matrix.of (fun a b=>
          MvPolynomial.eval (initialRootCoordinates r)
            (MvPolynomial.pderiv b (initialAffineSystemEquation (A a))))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=J⁻¹ i k := by
  exact initial_jacobian_inverse_entry_access_with_retained_oracle_proof F N u v source j c d hBits hHeight hPositive hN hu hv hSource
