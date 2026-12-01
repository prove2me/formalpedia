-- Prove2me | solution 4 for StudentTeacher976.Adaptivity.refutable_graph_complement_in_sigma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T19:11:01.557166+00:00
-- url     : https://prove2.me/submissions/39d6a1d4-b322-4e25-81c7-e3d956a0c163

import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention
import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_17.hex_7d.Thm_StudentTeacher976_Adaptivity_uniform_fully_refuted_history_language_in_sigma
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function

set_option autoImplicit false

section
set_option autoImplicit false
open QAdvFew.PoQOracle
namespace StudentTeacher976.Adaptivity

private def haltMachine (b : Bool) : OTM where
  k := 0
  g := 0
  δ := fun _ a c => (if b then 1 else 2, a, 1, c, 1)

private theorem haltMachine_result (b : Bool) (O : Oracle) (x : Word) :
    (haltMachine b).result O x 1 = some b := by
  cases b <;> rfl

private theorem altLen_const (lengths : List ℕ) (start : Bool) (P : Prop) :
    AvgPHETH.AltLen lengths start (fun _ => P) ↔ P := by
  induction lengths generalizing start with
  | nil => rfl
  | cons n ns ih =>
    cases start with
    | false =>
      simp only [AvgPHETH.AltLen, ih]
      constructor
      · intro h; exact h (List.replicate n false) (by simp)
      · exact fun h _ _ => h
    | true =>
      simp only [AvgPHETH.AltLen, ih]
      constructor
      · rintro ⟨w, hw, h⟩; exact h
      · intro h; exact ⟨List.replicate n false, by simp, h⟩

 theorem empty_mem_sigma (i : ℕ) : (∅ : Language) ∈ Sigma i := by
  refine ⟨haltMachine false, 1, List.replicate i 0, by simp, ?_, ?_⟩
  · intro s
    simpa using congrArg Option.isSome (haltMachine_result false (fun _ => false) s)
  · intro x
    simp only [Set.mem_empty_iff_false]
    have hres : ∀ ys : List Word,
        (haltMachine false).result (fun _ => false) (tup (x :: ys))
          ((1 : Polynomial ℕ).eval (tup (x :: ys)).length) = some true ↔ False := by
      intro ys
      simp [haltMachine_result]
    simp only [hres]
    exact (altLen_const _ true False).symm

 theorem univ_mem_sigma (i : ℕ) : (Set.univ : Language) ∈ Sigma i := by
  refine ⟨haltMachine true, 1, List.replicate i 0, by simp, ?_, ?_⟩
  · intro s
    simpa using congrArg Option.isSome (haltMachine_result true (fun _ => false) s)
  · intro x
    simp only [Set.mem_univ]
    have hres : ∀ ys : List Word,
        (haltMachine true).result (fun _ => false) (tup (x :: ys))
          ((1 : Polynomial ℕ).eval (tup (x :: ys)).length) = some true ↔ True := by
      intro ys
      simp [haltMachine_result]
    simp only [hres]
    exact (altLen_const _ true True).symm

private theorem bitOf_symOf (g : ℕ) (b : Bool) : OTM.bitOf (OTM.symOf g b) = some b := by
  cases b <;> rfl

theorem init_readBits (M : OTM) (x : Word) :
    OTM.readBits (M.init x).work (M.init x).whi = x := by
  classical
  have hmap : (List.range (x.length + 1)).map (fun j : ℕ => OTM.bitOf ((M.init x).work (j : ℤ))) =
      x.map some ++ [none] := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range]
      by_cases hj : j < x.length
      · rw [List.getElem_append_left (by simpa using hj), List.getElem_map]
        have hji : (j : ℤ) < x.length := by exact_mod_cast hj
        simp only [OTM.init, Int.natCast_nonneg, hji, and_self, if_true, Int.toNat_natCast]
        rw [List.getD_eq_getElem _ _ hj, bitOf_symOf]
      · have heq : j = x.length := by simp only [List.length_map, List.length_range] at hj1; omega
        subst j
        simp [OTM.init, OTM.bitOf, Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < M.g + 3 by omega)]
  unfold OTM.readBits
  change ((List.map (fun j : ℤ => OTM.bitOf ((M.init x).work j))
      ((List.range ((x.length : ℤ) + 1).toNat).flatMap (fun j : ℕ => [(j : ℤ)]))).takeWhile
      (·.isSome)).reduceOption = x
  rw [← List.map_eq_flatMap, List.map_map]
  change (((List.range ((x.length : ℤ) + 1).toNat).map (fun j : ℕ => OTM.bitOf ((M.init x).work (j : ℤ)))).takeWhile
      (·.isSome)).reduceOption = x
  have hnat : ((x.length : ℤ) + 1).toNat = x.length + 1 := by omega
  rw [hnat, hmap]
  clear hmap hnat
  induction x with
  | nil => rfl
  | cons b x ih => simpa using congrArg (List.cons b) ih

private theorem haltMachine_output (b : Bool) (O : Oracle) (x : Word) :
    (haltMachine b).output O x 1 = x := by
  change OTM.readBits (Function.update ((haltMachine b).init x).work 0
      (((haltMachine b).init x).work 0)) (max (x.length : ℤ) 0) = x
  rw [Function.update_eq_self, max_eq_left (by omega)]
  exact init_readBits (haltMachine b) x

 theorem inFP_id (i : ℕ) : InFP i (fun x => x) := by
  refine ⟨fun _ => false, haltMachine true, 1, ?_, ?_⟩
  · simpa using empty_mem_sigma i
  · intro x
    constructor
    · simpa using congrArg Option.isSome (haltMachine_result true (fun _ => false) x)
    · simpa using haltMachine_output true (fun _ => false) x

end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle Turing.MultiTapeTM

theorem pure_word_machine (f : Word → Word)
    (hf : ComputableTidilyInPolyTime f encBits encBits) (O : Oracle) :
    ∃ (M : OTM) (p : Polynomial ℕ), ∀ x : Word,
      M.result O x (p.eval x.length)=some ((f x).headD false) ∧
      M.output O x (p.eval x.length)=f x := by
  obtain ⟨M,hM⟩ := pure_function_native_realization f hf.computableInPolyTime
  obtain ⟨p,hp⟩ := hM O
  exact ⟨M,p,hp⟩

theorem pure_inFP (i : ℕ) (f : Word → Word)
    (hf : ComputableTidilyInPolyTime f encBits encBits) : InFP i f := by
  obtain ⟨M,p,hM⟩ := pure_word_machine f hf (fun _ => false)
  refine ⟨fun _ => false,M,p,by simpa using empty_mem_sigma i,?_⟩
  intro x
  exact ⟨by rw [(hM x).1]; rfl,(hM x).2⟩

end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.TupleCodec
open Turing.MultiTapeTM QAdvFew.PoQOracle

 def converter : Transducer Bool (Option Bool) where
   q₀ := none
   step
     | none, b => (some b, [])
     | some true, b => (none, [true,b])
     | some false, _ => (none, [false])
   final _ := []
   length_step_le q b := by cases q with
     | none => simp
     | some a => cases a <;> simp
   length_final_le _ := by simp

 theorem convert_nil : converter.run none [] = [] := rfl
 theorem convert_pair (a b : Bool) (w : List Bool) :
     converter.run none (a::b::w) = (if a then [true,b] else [false]) ++ converter.run none w := by
   cases a <;> rfl

 theorem convert_encoded (w v : List Bool) :
     converter.run none (w.flatMap (fun b => [true,b]) ++ [false,false] ++ v) =
       frame w ++ converter.run none v := by
   induction w with
   | nil => rfl
   | cons b w ih =>
     change true::b::converter.run none (w.flatMap (fun b => [true,b]) ++ [false,false] ++ v) =
       true::b::(frame w ++ converter.run none v)
     rw [ih]

 theorem convert_tup (ws : List (List Bool)) : converter.run none (tup ws) = encList encBits ws := by
   induction ws with
   | nil => rfl
   | cons w ws ih =>
     simp only [tup, List.flatMap_cons] at *
     rw [convert_encoded, ih, encList_cons]
     rfl

 def decodeTuple (w : List Bool) : List (List Bool) := frames (converter.run none w)

 theorem decode_tup (ws : List (List Bool)) : decodeTuple (tup ws) = ws := by
   rw [decodeTuple, convert_tup, frames_encList]
   exact List.map_id ws

 theorem converter_poly : ComputableInPolyTime (converter.run none) encBits encBits := by
   have htm (w : List Bool) := converter.computesInTimeAndSpace_toTM w
   apply ComputableInTimeAndSpace.computableInPolyTime (t := fun n => 2*n+3) (by fun_prop)
   refine ⟨0, _, inferInstance, converter.toTM, fun w => ?_⟩
   exact htm w

 theorem decoder_poly : ComputableInPolyTime decodeTuple encBits (encList encBits) := by
   exact computableInDegree_frames.computableInPolyTime.comp converter_poly

 def encoder : Transducer Bool Bool where
   q₀ := false
   step
     | false, true => (true, [true])
     | false, false => (false, [false,false])
     | true, b => (false, [b])
   final _ := []
   length_step_le q b := by cases q <;> cases b <;> simp
   length_final_le _ := by simp

 theorem encoder_frame (w v : List Bool) : encoder.run false (frame w ++ v) =
     (w.flatMap (fun b => [true,b]) ++ [false,false]) ++ encoder.run false v := by
   induction w with
   | nil => rfl
   | cons b w ih =>
     change true::b::encoder.run false (frame w ++ v) =
       true::b::((w.flatMap (fun b => [true,b]) ++ [false,false]) ++ encoder.run false v)
     rw [ih]

 theorem encoder_list (ws : List (List Bool)) : encoder.run false (encList encBits ws) = tup ws := by
   induction ws with
   | nil => rfl
   | cons w ws ih =>
     rw [encList_cons]
     change encoder.run false (frame w ++ encList encBits ws) = _
     rw [encoder_frame, ih]
     rfl

 theorem encoder_raw_poly : ComputableInPolyTime (encoder.run false) encBits encBits := by
   apply ComputableInTimeAndSpace.computableInPolyTime (t := fun n => 2*n+3) (by fun_prop)
   exact ⟨0, _, inferInstance, encoder.toTM, fun w => encoder.computesInTimeAndSpace_toTM w⟩

 theorem encode_poly : ComputableTidilyInPolyTime tup (encList encBits) encBits := by
   have hh := encoder_raw_poly.tidy.comp (ComputableTidilyInPolyTime.encode (encList encBits))
   exact hh.of_enc_eq fun ws => (encoder_list ws).symm

end StudentTeacher976.Adaptivity.TupleCodec
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle
 def RelationLanguage (R : SearchRelation) : Language := {s | ∃ x y,s=tup [x,y] ∧ R x y}
 theorem pair_mem_relation (R : SearchRelation) (x y : Word) : tup [x,y]∈RelationLanguage R ↔ R x y := by
   constructor
   · rintro ⟨a,b,he,h⟩
     have hd := congrArg TupleCodec.decodeTuple he
     simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
     obtain ⟨rfl,rfl⟩ := hd
     exact h
   · exact fun h => ⟨x,y,rfl,h⟩


end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CertifiedReply
open QAdvFew.PoQOracle Turing.MultiTapeTM
 def old (p : Polynomial ℕ) (x z : Word) : Word := z.take (p.eval x.length)
 theorem old_poly (p : Polynomial ℕ) : ComputableTidilyInPolyTime (fun q : Word × Word => old p q.1 q.2)
     (encPair encBits encBits) encBits := by
   have hp := ComputableTidilyInPolyTime.unary_eval p
   unfold old
   fun_prop
end StudentTeacher976.Adaptivity.CertifiedReply
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceTeacherData
open QAdvFew.PoQOracle Turing.MultiTapeTM
 def field (s : Word) (j : ℕ) : Word := (TupleCodec.decodeTuple s).getD j []
 theorem field_poly (j : ℕ) : ComputableTidilyInPolyTime (fun s => field s j) encBits encBits :=
   (ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) []).comp
     (TupleCodec.decoder_poly.tidy.prod (ComputableTidilyInPolyTime.const j))

end StudentTeacher976.Adaptivity.AdviceTeacherData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceEncoding
open QAdvFew.PoQOracle
 theorem tup_cons_length (a : Word) (l : List Word) : (tup (a::l)).length=2*a.length+2+(tup l).length := by
   have he : tup (a::l)=a.flatMap (fun b => [true,b]) ++ [false,false] ++ tup l := rfl
   rw [he]
   simp only [List.length_append,List.length_cons,List.length_nil]
   have hh : (a.flatMap fun b => [true,b]).length=2*a.length := by simp [Nat.mul_comm]
   rw [hh]

 theorem tup_pair_length (a b : Word) : (tup [a,b]).length=2*a.length+2*b.length+4 := by
   rw [tup_cons_length,tup_cons_length]
   change _+2+(2*b.length+2+0)=_
   omega
 theorem tup_bound (l : List Word) (B : ℕ) (h : ∀ w ∈ l, w.length ≤ B) :
     (tup l).length ≤ 2*l.length*(B+1) := by
   induction l with
   | nil => simp [tup]
   | cons a l ih =>
     have ha := h a List.mem_cons_self
     have hl := ih (fun w hw => h w (List.mem_cons_of_mem a hw))
     rw [tup_cons_length,List.length_cons]
     nlinarith

end StudentTeacher976.Adaptivity.AdviceEncoding
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.RefutableComplement
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

private theorem poly_mono (p : Polynomial ℕ) {n m : ℕ} (h : n ≤ m) : p.eval n ≤ p.eval m := by
  simp only [Polynomial.eval_eq_sum,Polynomial.sum]
  apply Finset.sum_le_sum
  intro j hj
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h j)

 def pairCode (s : Word) : Word := tup [field s 0,field s 1]
 def cpu (F : Word → Word) (p : Polynomial ℕ) (s : Word) : Word :=
   let input := field s 0
   let z := field s 1
   if pairCode input=input then [!(F (tup [field input 0,field input 1,CertifiedReply.old p (field input 0) z])).headD false] else [true]
 theorem pairCode_poly : ComputableTidilyInPolyTime pairCode encBits encBits := by
   have h0 := field_poly 0
   have h1 := field_poly 1
   unfold pairCode
   apply TupleCodec.encode_poly.comp
   fun_prop
 theorem cpu_encoded {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R) (F : Word → Word)
     (hF : ∀ x y z,(F (tup [x,y,z])).headD false=true ↔ P.test x y z) (s z : Word) :
     (cpu F P.refutationLength (tup [s,z])).headD false=true ↔
       pairCode s≠s ∨ ¬ P.test (field s 0) (field s 1) (CertifiedReply.old P.refutationLength (field s 0) z) := by
   by_cases hs : pairCode s=s
   · simp only [cpu,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,hs,if_true,
       List.headD_cons,Bool.not_eq_true',Bool.eq_false_iff,ne_eq]
     rw [hF]
     simp only [hs,ne_eq,not_true_eq_false,false_or]
   · simp only [cpu,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,hs,if_false,
       List.headD_cons,hs,ne_eq,not_false_eq_true,true_or]

 theorem complement_language_eq {i : ℕ} {R : SearchRelation}
     (P : RefutablePresentation i R) (F : Word → Word)
     (hFtr : ∀ x y z,(F (tup [x,y,z])).headD false=true ↔ P.test x y z) :
     {x | ∃ z : Word,z.length=P.refutationLength.eval x.length ∧
       (cpu F P.refutationLength (tup [x,z])).headD false=true}=(RelationLanguage R)ᶜ := by
   classical
   ext s
   change (∃ z : Word,z.length=P.refutationLength.eval s.length ∧
     (cpu F P.refutationLength (tup [s,z])).headD false=true) ↔ ¬ s∈RelationLanguage R
   by_cases hs : pairCode s=s
   · have hsmem : s∈RelationLanguage R ↔ R (field s 0) (field s 1) := by
       conv_lhs => rw [← hs]
       exact pair_mem_relation R _ _
     rw [hsmem]
     have hlen : (field s 0).length≤ s.length := by
       have hl := AdviceEncoding.tup_pair_length (field s 0) (field s 1)
       change (pairCode s).length=_ at hl
       rw [hs] at hl
       omega
     have hp := poly_mono P.refutationLength hlen
     constructor
     · rintro ⟨z,hz,hztest⟩
       have hbad := (cpu_encoded P F hFtr s z).mp hztest
       have hbadP := hbad.resolve_left (not_not_intro hs)
       intro hR
       apply hbadP
       apply (P.represents _ _).mp hR
       simp only [CertifiedReply.old,List.length_take,hz,Nat.min_eq_left hp]
     · intro hnot
       have hnotAll := mt (P.represents _ _).mpr hnot
       push_neg at hnotAll
       obtain ⟨z,hz,hbad⟩ := hnotAll
       let v := z ++ List.replicate (P.refutationLength.eval s.length-z.length) false
       refine ⟨v,?_,(cpu_encoded P F hFtr s v).mpr (Or.inr ?_)⟩
       · simp only [v,List.length_append,List.length_replicate]
         rw [hz]
         omega
       · have hez : CertifiedReply.old P.refutationLength (field s 0) v=z := by
           unfold CertifiedReply.old v
           rw [← hz,List.take_left]
         rwa [hez]
   · have hnot : ¬ s∈RelationLanguage R := by
       rintro ⟨x,y,rfl,hxy⟩
       apply hs
       simp [pairCode,field,TupleCodec.decode_tup]
     refine ⟨fun _ => hnot,?_⟩
     intro _
     exact ⟨List.replicate (P.refutationLength.eval s.length) false,by simp,
       (cpu_encoded P F hFtr s _).mpr (Or.inl hs)⟩


end StudentTeacher976.Adaptivity.RefutableComplement
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.RefutableComplementOracle
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
noncomputable section

def argument (p : Polynomial ℕ) (u : Word) : Word :=
  tup [field (field u 0) 0,field (field u 0) 1,
    CertifiedReply.old p (field (field u 0) 0) (field u 1)]
def post (v : Word) : Word :=
  [decide (RefutableComplement.pairCode (field (field v 0) 0)≠field (field v 0) 0) ||
    !(field v 1).headD false]

theorem argument_poly (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (argument p) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hp := CertifiedReply.old_poly p
  unfold argument
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem post_poly : ComputableTidilyInPolyTime post encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hp := RefutableComplement.pairCode_poly
  unfold post
  apply ComputableTidilyInPolyTime.bitsCons
  · fun_prop
  · exact ComputableTidilyInPolyTime.const []

theorem composed_eq (F : Word → Word) (p : Polynomial ℕ) (u : Word) :
    post (tup [u,F (argument p u)])=RefutableComplement.cpu F p u := by
  by_cases he : RefutableComplement.pairCode (field u 0)=field u 0
  · simp [post,argument,RefutableComplement.cpu,field,TupleCodec.decode_tup] at he ⊢
    simp [he]
  · simp [post,argument,RefutableComplement.cpu,field,TupleCodec.decode_tup] at he ⊢
    simp [he]


end
end StudentTeacher976.Adaptivity.RefutableComplementOracle
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.LosingHistoryGraphConnection
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

private theorem triple_mem_test (test : Word → Word → Word → Prop) (x y z : Word) :
    (∃ a b c,tup [x,y,z]=tup [a,b,c] ∧ test a b c) ↔ test x y z := by
  constructor
  · rintro ⟨a,b,c,he,h⟩
    have hd := congrArg TupleCodec.decodeTuple he
    simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
    obtain ⟨rfl,rfl,rfl⟩ := hd
    exact h
  · exact fun h => ⟨x,y,z,rfl,h⟩

def triple (s : Word) : Word := tup [field s 0,field s 1,field s 2]
def projection (s : Word) : Word := tup [field s 0,field s 2]
def gate (s : Word) : Word :=
  [decide (triple (field s 0)=field s 0) && !(field s 1).headD false]

theorem triple_poly : ComputableTidilyInPolyTime triple encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  unfold triple
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem projection_poly : ComputableTidilyInPolyTime projection encBits encBits := by
  have h0 := field_poly 0
  have h2 := field_poly 2
  unfold projection
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem gate_poly : ComputableTidilyInPolyTime gate encBits encBits := by
  have ht := triple_poly
  have h0 := field_poly 0
  have h1 := field_poly 1
  unfold gate
  fun_prop

theorem test_efficient (i : ℕ) (C : Word → Word) (hC : InFP i C) :
    {s | ∃ x y z,s=tup [x,y,z] ∧ ¬(C (tup [x,z])).headD false=true}∈Delta i := by
  let E := fun s => C (projection s)
  have hE : InFP i E := uniform_oracle_function_composition i projection C
    (pure_inFP i _ projection_poly) hC
  let D := fun s => gate (tup [s,E s])
  have hD : InFP i D := uniform_oracle_function_composition i _ gate
    (uniform_oracle_input_retention i E hE) (pure_inFP i _ gate_poly)
  apply (delta_decision_iff_uniform_boolean_function i _).mpr
  refine ⟨D,hD,?_⟩
  intro s
  have hs : (D s).headD false=true ↔ triple s=s ∧
      ¬(C (tup [field s 0,field s 2])).headD false=true := by
    simp only [D,gate,E,projection,field,TupleCodec.decode_tup,List.getD_cons_zero,
      List.getD_cons_succ,List.headD_cons,Bool.and_eq_true_iff,decide_eq_true_eq,
      Bool.not_eq_true',Bool.eq_false_iff]
  rw [hs]
  constructor
  · rintro ⟨x,y,z,rfl,h⟩
    exact ⟨by simp [triple,field,TupleCodec.decode_tup],by simpa [field,TupleCodec.decode_tup] using h⟩
  · rintro ⟨he,h⟩
    exact ⟨field s 0,field s 1,field s 2,he.symm,h⟩

theorem graph (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R) :
    ({s : Word | ∃ x y,s=tup [x,y] ∧ R x y} : Language)ᶜ∈Sigma (i+1) := by
  classical
  obtain ⟨F,hF,hFs⟩ := (delta_decision_iff_uniform_boolean_function i _).mp P.efficient
  have hFtr (x y z : Word) : (F (tup [x,y,z])).headD false=true ↔ P.test x y z :=
    (hFs _).symm.trans (triple_mem_test P.test x y z)
  let E := fun s => F (RefutableComplementOracle.argument P.refutationLength s)
  have hE : InFP i E := uniform_oracle_function_composition i _ F
    (pure_inFP i _ (RefutableComplementOracle.argument_poly P.refutationLength)) hF
  let C := fun s => RefutableComplementOracle.post (tup [s,E s])
  have hC : InFP i C := uniform_oracle_function_composition i _ RefutableComplementOracle.post
    (uniform_oracle_input_retention i E hE) (pure_inFP i _ RefutableComplementOracle.post_poly)
  have hCeq (s : Word) : C s=RefutableComplement.cpu F P.refutationLength s :=
    RefutableComplementOracle.composed_eq F P.refutationLength s
  let test : Word → Word → Word → Prop := fun x _ z => ¬(C (tup [x,z])).headD false=true
  let f : Student := fun _ _ _ => [[]]
  have hf : UniformStudent i f :=
    ⟨fun _ => tup [[]],pure_inFP i _ (ComputableTidilyInPolyTime.const _),fun _ _ _ => rfl⟩
  have h1 : PolyTimeLength (fun _ => 1) :=
    pure_inFP 0 _ (ComputableTidilyInPolyTime.const [true])
  have hcount : ∀ (x : Word) (t : ℕ) (H : List (List Word)),t<resource (fun _ => 1) x.length →
      HistoryShape t (resource (fun _ => 1) x.length) (P.refutationLength.eval x.length) H →
      (f x t H).length=resource (fun _ => 1) x.length := by
    intro x t H ht hH
    rfl
  have hsig := uniform_fully_refuted_history_language_in_sigma i test (test_efficient i C hC)
    P.refutationLength (fun _ => 1) (fun _ => 1) h1 h1 f hf hcount
  have heq : {x : Word | ∃ H : List (List Word),
      HistoryShape (resource (fun _ => 1) x.length) (resource (fun _ => 1) x.length)
        (P.refutationLength.eval x.length) H ∧
      ∀ t,t<resource (fun _ => 1) x.length → ∀ j,j<resource (fun _ => 1) x.length →
        ¬test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j [])}=
      {x : Word | ∃ z : Word,z.length=P.refutationLength.eval x.length ∧
        (C (tup [x,z])).headD false=true} := by
    ext x
    constructor
    · rintro ⟨H,hH,hno⟩
      obtain ⟨row,rfl⟩ := List.length_eq_one_iff.mp hH.1
      obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp (hH.2 row (by simp)).1
      subst row
      have hwidth := (hH.2 [z] (by simp)).2 z (by simp)
      refine ⟨z,hwidth,?_⟩
      have hn := hno 0 (by simp [resource]) 0 (by simp [resource])
      exact not_not.mp (by simpa only [test,f,List.getD_cons_zero] using hn)
    · rintro ⟨z,hz,hyes⟩
      refine ⟨[[z]],⟨rfl,?_⟩,?_⟩
      · intro row hrow
        have he : row=[z] := by simpa using hrow
        subst row
        refine ⟨rfl,?_⟩
        intro w hw
        have he : w=z := by simpa using hw
        rw [he]
        exact hz
      · intro t ht j hj
        have ht0 : t=0 := by change t<1 at ht;omega
        have hj0 : j=0 := by change j<1 at hj;omega
        subst t
        subst j
        simpa only [test,f,List.getD_cons_zero] using not_not_intro hyes
  rw [heq] at hsig
  have hc : {x : Word | ∃ z : Word,z.length=P.refutationLength.eval x.length ∧
      (C (tup [x,z])).headD false=true}=(RelationLanguage R)ᶜ := by
    simp_rw [hCeq]
    exact RefutableComplement.complement_language_eq P F hFtr
  rwa [hc] at hsig
end StudentTeacher976.Adaptivity.LosingHistoryGraphConnection
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R) :
    ({s : Word | ∃ x y,s=tup [x,y] ∧ R x y} : Language)ᶜ∈StudentTeacher976.Adaptivity.Sigma (i+1) := LosingHistoryGraphConnection.graph i R P
end
