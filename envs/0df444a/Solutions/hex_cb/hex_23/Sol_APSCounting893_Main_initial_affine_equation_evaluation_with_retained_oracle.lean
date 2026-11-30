-- Prove2me | solution 1 for APSCounting893.Main.initial_affine_equation_evaluation_with_retained_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T00:55:51.723706+00:00
-- url     : https://prove2.me/submissions/fbb943fc-823c-46c6-9771-110eb3ca108c

import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Mathlib.Data.Finset.Image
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
noncomputable def rationalIntegerInterval (s d : ℕ) : Finset ℚ:=
  Finset.univ.image (fun t : Fin (d+1)=>((s+t.val+1 : ℕ) : ℚ))
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula

noncomputable def naturalPowerFormula (a e : Word → ℕ) (x : Word) :
    ConstantFreeRationalFormula Word :=
  .prod (e x) (fun _=>naturalConstantFormula a x)
lemma natural_power_formula_uniform (a e : Word → ℕ)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (he : ComputableTidilyInPolyTime e encBits encNat) :
    UniformRationalFormulaFamily (naturalPowerFormula a e) :=
  uniform_rational_formula_prod e (fun q : Word × ℕ=>q.1) (naturalConstantFormula a)
    he (fst encBits encNat) (natural_constant_formula_uniform a ha)
lemma natural_power_formula_value (a e : Word → ℕ) (x : Word) (v : Word → ℚ) :
    (naturalPowerFormula a e x).eval v=(a x : ℚ)^(e x) := by
  simp [naturalPowerFormula,eval,natural_constant_formula_value]
lemma natural_power_formula_depth (a e : Word → ℕ) (x : Word) :
    (naturalPowerFormula a e x).depth ≤ 2 := by
  change Finset.univ.sup (fun _ : Fin (e x)=>(naturalConstantFormula a x).depth)+1 ≤ 2
  exact Nat.add_le_add_right (Finset.sup_le (fun _ _=>natural_constant_formula_depth a x)) 1

def initialEvalPointWord (source : Word × ℕ → Word) (u : Word) : Word :=
  source (unframe (unframe u),ofBits (dropFrame u))
def initialEvalBase (s : Word → ℕ) (u : Word) : ℕ :=
  s (unframe (unframe u))+ofBits (dropFrame (unframe u))+1
noncomputable def initialEvalCoordinate (n : Word → ℕ) (source : Word × ℕ → Word)
    (u : Word) : ConstantFreeRationalFormula Word :=
  if ofBits (dropFrame u) < n (unframe (unframe u)) then .input (initialEvalPointWord source u)
  else .one
noncomputable def initialEvalPower (s : Word → ℕ) (u : Word) :
    ConstantFreeRationalFormula Word :=
  naturalPowerFormula (initialEvalBase s) (fun z=>ofBits (dropFrame z)) u
noncomputable def initialEvalTermBranch (n s : Word → ℕ) (source : Word × ℕ → Word)
    (w : Word) : ConstantFreeRationalFormula Word :=
  if ofBits (dropFrame w)=0 then initialEvalCoordinate n source (unframe w)
  else initialEvalPower s (unframe w)
noncomputable def initialEvalTerm (n s : Word → ℕ) (source : Word × ℕ → Word)
    (u : Word) : ConstantFreeRationalFormula Word :=
  .prod 2 (fun k=>initialEvalTermBranch n s source (differenceIndexWord (u,k.val)))
noncomputable def initialEvalLinear (n s : Word → ℕ) (source : Word × ℕ → Word)
    (z : Word) : ConstantFreeRationalFormula Word :=
  .sum (n (unframe z)+1) (fun i=>initialEvalTerm n s source (differenceIndexWord (z,i.val)))
noncomputable def initialAffineEvaluationFormula (n d s : Word → ℕ)
    (source : Word × ℕ → Word) (x : Word) : ConstantFreeRationalFormula Word :=
  .prod (d x+1) (fun b=>initialEvalLinear n s source (differenceIndexWord (x,b.val)))

lemma initial_affine_evaluation_formula_uniform (n d s : Word → ℕ)
    (source : Word × ℕ → Word)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hs : ComputableTidilyInPolyTime s encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits) :
    UniformRationalFormulaFamily (initialAffineEvaluationFormula n d s source) := by
  have hRoot:=ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe
  have hIndex:=bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hBase : ComputableTidilyInPolyTime (initialEvalBase s) encBits encNat :=
    binary_add' (binary_add' (hs.comp hRoot)
      (bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp ComputableTidilyInPolyTime.unframe))) (const 1)
  have hCoordRaw:=uniform_rational_formula_native_conditional
    (fun u=>decide (ofBits (dropFrame u) < n (unframe (unframe u))))
    (binary_lt' hIndex (hn.comp hRoot)) _ _
    (uniform_native_input_formula (initialEvalPointWord source) (hSource.comp (hRoot.prod hIndex)))
    uniform_rational_formula_one
  have hCoord : UniformRationalFormulaFamily (initialEvalCoordinate n source) := by
    change UniformRationalFormulaFamily (fun u=>if ofBits (dropFrame u) < n (unframe (unframe u))
      then .input (initialEvalPointWord source u) else .one)
    simpa only [decide_eq_true_eq] using hCoordRaw
  have hPower:=natural_power_formula_uniform (initialEvalBase s) (fun u=>ofBits (dropFrame u))
    hBase hIndex
  have hBranchRaw:=uniform_rational_formula_native_conditional
    (fun w=>decide (ofBits (dropFrame w)=0))
    (decide_eq' hIndex (const 0)) _ _
    (uniform_rational_formula_precompose _ unframe hCoord ComputableTidilyInPolyTime.unframe)
    (uniform_rational_formula_precompose _ unframe hPower ComputableTidilyInPolyTime.unframe)
  have hBranch : UniformRationalFormulaFamily (initialEvalTermBranch n s source) := by
    change UniformRationalFormulaFamily (fun w=>if ofBits (dropFrame w)=0
      then initialEvalCoordinate n source (unframe w) else initialEvalPower s (unframe w))
    simpa only [decide_eq_true_eq,initialEvalPower] using hBranchRaw
  have hTerm:=uniform_rational_formula_prod (fun _ : Word=>2) differenceIndexWord
    (initialEvalTermBranch n s source) (const 2) native_differenceIndexWord hBranch
  have hLinear:=uniform_rational_formula_sum (fun z=>n (unframe z)+1) differenceIndexWord
    (initialEvalTerm n s source)
    (binary_add' (hn.comp ComputableTidilyInPolyTime.unframe) (const 1)) native_differenceIndexWord hTerm
  exact uniform_rational_formula_prod (fun x=>d x+1) differenceIndexWord
    (initialEvalLinear n s source) (binary_add' hd (const 1)) native_differenceIndexWord hLinear

lemma initial_eval_term_value (n s : Word → ℕ) (source : Word × ℕ → Word)
    (u : Word) (v : Word → ℚ) :
    (initialEvalTerm n s source u).eval v =
      (if ofBits (dropFrame u) < n (unframe (unframe u)) then v (initialEvalPointWord source u) else 1)*
        (initialEvalBase s u : ℚ)^(ofBits (dropFrame u)) := by
  simp only [initialEvalTerm,eval,Fin.prod_univ_two,Fin.val_zero,Fin.val_one]
  have h0 : initialEvalTermBranch n s source (differenceIndexWord (u,0))=initialEvalCoordinate n source u := by
    simp only [initialEvalTermBranch,differenceIndexWord,unframe_frame_append,dropFrame_frame_append,
      ofBits,Nat.foldr_bit_bits,ite_true]
  have h1 : initialEvalTermBranch n s source (differenceIndexWord (u,1))=initialEvalPower s u := by
    simp only [initialEvalTermBranch,differenceIndexWord,unframe_frame_append,dropFrame_frame_append,
      ofBits,Nat.foldr_bit_bits,Nat.one_ne_zero,ite_false]
  rw [h0,h1]
  simp only [initialEvalPower,natural_power_formula_value,initialEvalCoordinate]
  split_ifs <;> rfl

lemma initial_eval_term_depth (n s : Word → ℕ) (source : Word × ℕ → Word) (u : Word) :
    (initialEvalTerm n s source u).depth ≤ 3 := by
  change Finset.univ.sup (fun k : Fin 2=>
    (initialEvalTermBranch n s source (differenceIndexWord (u,k.val))).depth)+1 ≤ 3
  apply Nat.add_le_add_right (Finset.sup_le _) 1
  intro k hk
  dsimp only [initialEvalTermBranch]
  split_ifs
  · unfold initialEvalCoordinate
    split_ifs <;> simp [depth]
  · exact natural_power_formula_depth _ _ _

lemma initial_affine_evaluation_formula_depth (n d s : Word → ℕ)
    (source : Word × ℕ → Word) (x : Word) :
    (initialAffineEvaluationFormula n d s source x).depth ≤ 5 := by
  change Finset.univ.sup (fun b : Fin (d x+1)=>
    (initialEvalLinear n s source (differenceIndexWord (x,b.val))).depth)+1 ≤ 5
  apply Nat.add_le_add_right (Finset.sup_le _) 1
  intro b hb
  change Finset.univ.sup (fun i : Fin (n (unframe (differenceIndexWord (x,b.val)))+1)=>
    (initialEvalTerm n s source (differenceIndexWord (differenceIndexWord (x,b.val),i.val))).depth)+1 ≤ 4
  exact Nat.add_le_add_right (Finset.sup_le (fun i hi=>initial_eval_term_depth _ _ _ _)) 1

lemma initial_affine_evaluation_formula_value (n d s : Word → ℕ)
    (source : Word × ℕ → Word) (x : Word) (v : Word → ℚ)
    (z : Fin (n x) → ℚ) (hPoint : ∀ i : Fin (n x),v (source (x,i.val))=z i) :
    (initialAffineEvaluationFormula n d s source x).eval v =
      MvPolynomial.eval z (initialAffineSystemEquation (rationalIntegerInterval (s x) (d x))) := by
  classical
  simp only [initialAffineEvaluationFormula,eval]
  rw [show MvPolynomial.eval z (initialAffineSystemEquation (rationalIntegerInterval (s x) (d x)))=
      ∏ b : Fin (d x+1),(((s x+b.val+1 : ℕ) : ℚ)^(n x)+
        ∑ i : Fin (n x),((s x+b.val+1 : ℕ) : ℚ)^i.val*z i) by
    simp only [initialAffineSystemEquation,map_prod,rationalIntegerInterval]
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro b hb
      simp only [initialAffineLinearForm,map_add,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
    · intro a ha b hb hEq
      apply Fin.ext
      have he : s x+a.val+1=s x+b.val+1:=Nat.cast_injective hEq
      omega]
  apply Finset.prod_congr rfl
  intro b hb
  have hLin : initialEvalLinear n s source (differenceIndexWord (x,b.val))=
      .sum (n x+1) (fun i=>initialEvalTerm n s source
        (differenceIndexWord (differenceIndexWord (x,b.val),i.val))) := by
    unfold initialEvalLinear
    rw [show unframe (differenceIndexWord (x,b.val))=x from unframe_frame_append x b.val.bits]
  rw [hLin]
  simp only [eval,initial_eval_term_value,differenceIndexWord,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits,
    initialEvalBase,initialEvalPointWord]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,unframe_frame_append,Nat.lt_irrefl,ite_false,one_mul]
  have hTerms : (∑ i : Fin (n x),(if i.val < n x then v (source (x,i.val)) else 1)*
      ((s x+b.val+1 : ℕ) : ℚ)^i.val)=
      ∑ i : Fin (n x),((s x+b.val+1 : ℕ) : ℚ)^i.val*z i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos i.isLt,hPoint,mul_comm]
  rw [hTerms,add_comm]
end APSCounting893.Main
end Component_9

section Component_10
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
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode : ComputableTidilyInPolyTime (fun p : Word × List ℕ=>formulaNodeCode p.1 p.2) (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma initial_affine_equation_evaluation_with_retained_oracle_proof
    (F n d s : Word → ℕ) (source : Word × ℕ → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hs : ComputableTidilyInPolyTime s encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+22199) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 7 true++x)=F x) ∧
      ∀ (x : Word) (z : Fin (n x) → ℚ),
        (∀ i : Fin (n x),rationalNodeValue F (source (x,i.val))=z i) →
        rationalNodeValue G (formulaNodeCode x [])=
          MvPolynomial.eval z (initialAffineSystemEquation (rationalIntegerInterval (s x) (d x))) := by
  let mag : Word × Word → Word:=fun p=>rationalNodeMagnitude p.2
  let sign : Word × Word → Word:=fun p=>rationalNodeSign p.2
  let den : Word × Word → Word:=fun p=>rationalNodeDenominator p.2
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hCarry,hValue⟩:=
    uniform_rational_formula_with_retained_oracle F (initialAffineEvaluationFormula n d s source)
      mag sign den 5 j c h hBits hHeight (fun x i=>hPositive i)
      (native_rationalNodeMagnitude.comp (snd encBits encBits))
      (native_rationalNodeSign.comp (snd encBits encBits))
      (native_rationalNodeDenominator.comp (snd encBits encBits))
      (initial_affine_evaluation_formula_uniform n d s source hn hd hs hSource)
      (initial_affine_evaluation_formula_depth n d s source)
  refine ⟨G,C,D,?_,hGHeight,hGPos,hCarry,?_⟩
  · have hLevel : j+4+4439*5=j+22199:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x z hPoint
    have hv:=hValue x
    change rationalNodeValue G (formulaNodeCode x [])=_ at hv
    rw [hv]
    apply initial_affine_evaluation_formula_value n d s source x _ z
    exact hPoint
end APSCounting893.Main
end Component_12

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F n d s : Word → ℕ) (source : Word × ℕ → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hs : ComputableTidilyInPolyTime s encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+22199) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 7 true++x)=F x) ∧
      ∀ (x : Word) (z : Fin (n x) → ℚ),
        (∀ i : Fin (n x),rationalNodeValue F (source (x,i.val))=z i) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval z (initialAffineSystemEquation (Finset.univ.image (fun t : Fin (d x+1)=>((s x+t.val+1 : ℕ) : ℚ)))) := by
  exact initial_affine_equation_evaluation_with_retained_oracle_proof F n d s source j c h hBits hHeight hPositive hn hd hs hSource
