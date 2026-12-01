-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.smaller_presentation_has_hard_refutation_task
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:47:34.396262+00:00
-- url     : https://prove2.me/submissions/5763330d-1ebe-4b30-b19b-16f59d267ba8

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_0d.hex_6e.Thm_StudentTeacher976_Adaptivity_delta_boolean_closure
import Theorems.hex_4e.hex_a6.Thm_StudentTeacher976_Adaptivity_delta_uniform_guarded_preimage
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Theorems.hex_70.hex_a4.Thm_StudentTeacher976_Adaptivity_decidable_promise_total_search_completion
import Theorems.hex_a8.hex_e0.Thm_StudentTeacher976_Adaptivity_presented_separation_under_advised_translation
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_9d.hex_57.Thm_StudentTeacher976_Adaptivity_advised_oracle_function_composition
import Theorems.hex_1f.hex_23.Thm_StudentTeacher976_Adaptivity_advised_oracle_input_retention

set_option autoImplicit false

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
namespace StudentTeacher976.Adaptivity.PromiseRefutationData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

private theorem triple_mem (T : Word → Word → Word → Prop) (x y z : Word) :
    (∃ a b c,tup [x,y,z]=tup [a,b,c] ∧ T a b c) ↔ T x y z := by
  constructor
  · rintro ⟨a,b,c,he,h⟩
    have hd := congrArg TupleCodec.decodeTuple he
    simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
    obtain ⟨rfl,rfl,rfl⟩ := hd
    exact h
  · exact fun h => ⟨x,y,z,rfl,h⟩

private theorem pair_mem (T : SearchRelation) (x y : Word) :
    (∃ a b,tup [x,y]=tup [a,b] ∧ T a b) ↔ T x y := by
  constructor
  · rintro ⟨a,b,he,h⟩
    have hd := congrArg TupleCodec.decodeTuple he
    simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
    obtain ⟨rfl,rfl⟩ := hd
    exact h
  · exact fun h => ⟨x,y,rfl,h⟩

def sourceArg (s : Word) : Word := tup [field s 0,field s 1,field s 2]
def pairFlag (s : Word) : Bool := decide (tup [field s 0,field s 1]=s)
def sourceFlag (p : Polynomial ℕ) (s : Word) : Bool :=
  decide ((field s 2).length=p.eval (field s 0).length)

theorem sourceArg_poly : ComputableTidilyInPolyTime sourceArg encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  unfold sourceArg
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem pairFlag_poly : ComputableTidilyInPolyTime pairFlag encBits encBool := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hp : ComputableTidilyInPolyTime (fun s : Word => tup [field s 0,field s 1]) encBits encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  exact hp.decide_eq' ComputableTidilyInPolyTime.id'

theorem sourceFlag_poly (p : Polynomial ℕ) : ComputableTidilyInPolyTime (sourceFlag p) encBits encBool :=
  (ComputableTidilyInPolyTime.length_bits.comp (field_poly 2)).decide_eq'
    ((ComputableTidilyInPolyTime.unary_eval p).comp (ComputableTidilyInPolyTime.length_bits.comp (field_poly 0)))

def sourceBad {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R) (s : Word) : Prop :=
  (field s 2).length=P.refutationLength.eval (field s 0).length ∧
    ¬P.test (field s 0) (field s 1) (field s 2)

theorem sourceBad_delta {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R) :
    {s | sourceBad P s}∈Delta i := by
  let L : Language := {u | ∃ x y z,u=tup [x,y,z] ∧ P.test x y z}
  have hc := (delta_boolean_closure i L L P.efficient P.efficient).1
  have h := delta_uniform_guarded_preimage i Lᶜ hc sourceArg (pure_inFP i _ sourceArg_poly)
    (sourceFlag P.refutationLength) (sourceFlag_poly P.refutationLength)
  have harg (s : Word) : sourceArg s∈L ↔ P.test (field s 0) (field s 1) (field s 2) :=
    triple_mem P.test _ _ _
  have heq : {s : Word | sourceFlag P.refutationLength s=true ∧ sourceArg s∈Lᶜ}=
      {s | sourceBad P s} := by
    ext s
    simp only [Set.mem_setOf_eq,Set.mem_compl_iff,harg,sourceFlag,decide_eq_true_eq,sourceBad]
  rwa [heq] at h

def targetArg (u : Word) : Word := tup [field (field u 0) 0,field (field u 0) 1,field u 1]
def targetFlag (p : Polynomial ℕ) (u : Word) : Bool :=
  pairFlag u && decide ((field u 1).length=p.eval (field (field u 0) 0).length)

theorem targetArg_poly : ComputableTidilyInPolyTime targetArg encBits encBits := by
  have hx := (field_poly 0).comp (field_poly 0)
  have hy := (field_poly 1).comp (field_poly 0)
  have hv := field_poly 1
  unfold targetArg
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem targetFlag_poly (p : Polynomial ℕ) : ComputableTidilyInPolyTime (targetFlag p) encBits encBool := by
  have hx := (field_poly 0).comp (field_poly 0)
  have hlen := ComputableTidilyInPolyTime.length_bits.comp (field_poly 1)
  have hw := (ComputableTidilyInPolyTime.unary_eval p).comp (ComputableTidilyInPolyTime.length_bits.comp hx)
  exact pairFlag_poly.bool_and' (hlen.decide_eq' hw)

def targetBad {i : ℕ} {R : SearchRelation} (Q : RefutablePresentation i R) (s v : Word) : Prop :=
  v.length=Q.refutationLength.eval (field s 0).length ∧ ¬Q.test (field s 0) (field s 1) v

theorem targetBad_delta {i : ℕ} {R : SearchRelation} (Q : RefutablePresentation i R) :
    {u | ∃ s v,u=tup [s,v] ∧ targetBad Q s v}∈Delta i := by
  let L : Language := {u | ∃ x y z,u=tup [x,y,z] ∧ Q.test x y z}
  have hc := (delta_boolean_closure i L L Q.efficient Q.efficient).1
  have h := delta_uniform_guarded_preimage i Lᶜ hc targetArg (pure_inFP i _ targetArg_poly)
    (targetFlag Q.refutationLength) (targetFlag_poly Q.refutationLength)
  have harg (u : Word) : targetArg u∈L ↔ Q.test (field (field u 0) 0) (field (field u 0) 1) (field u 1) :=
    triple_mem Q.test _ _ _
  have heq : {u : Word | targetFlag Q.refutationLength u=true ∧ targetArg u∈Lᶜ}=
      {u | ∃ s v,u=tup [s,v] ∧ targetBad Q s v} := by
    ext u
    simp only [Set.mem_setOf_eq,Set.mem_compl_iff,harg,targetFlag,pairFlag,Bool.and_eq_true_iff,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨he,hlen⟩,hn⟩
      exact ⟨field u 0,field u 1,he.symm,hlen,hn⟩
    · rintro ⟨s,v,rfl,hv,hn⟩
      simpa only [field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ] using
        (show (tup [s,v]=tup [s,v] ∧ v.length=Q.refutationLength.eval (field s 0).length) ∧
          ¬Q.test (field s 0) (field s 1) v from ⟨⟨rfl,hv⟩,hn⟩)
  rwa [heq] at h

theorem pair_domain_delta (i : ℕ) (V : Language) (hV : V∈Delta i) :
    {u | ∃ s v,u=tup [s,v] ∧ s∈V}∈Delta i := by
  have h := delta_uniform_guarded_preimage i V hV (fun s => field s 0)
    (pure_inFP i _ (field_poly 0)) pairFlag pairFlag_poly
  have heq : {u : Word | pairFlag u=true ∧ field u 0∈V}=
      {u | ∃ s v,u=tup [s,v] ∧ s∈V} := by
    ext u
    constructor
    · rintro ⟨he,hv⟩
      exact ⟨field u 0,field u 1,(of_decide_eq_true he).symm,hv⟩
    · rintro ⟨s,v,rfl,hv⟩
      simp [pairFlag,field,TupleCodec.decode_tup,hv]
  rwa [heq] at h

theorem guarded_delta {i : ℕ} {R : SearchRelation} (P Q : RefutablePresentation i R) :
    {u | ∃ s v,u=tup [s,v] ∧ sourceBad P s ∧ targetBad Q s v}∈Delta i := by
  have hraw := (delta_boolean_closure i _ _ (pair_domain_delta i _ (sourceBad_delta P)) (targetBad_delta Q)).2.1
  have h : ({u | ∃ s v,u=tup [s,v] ∧ sourceBad P s} ∩
      {u | ∃ s v,u=tup [s,v] ∧ targetBad Q s v})∈Delta i := hraw
  have heq : ({u | ∃ s v,u=tup [s,v] ∧ sourceBad P s} ∩
      {u | ∃ s v,u=tup [s,v] ∧ targetBad Q s v})=
      {u | ∃ s v,u=tup [s,v] ∧ sourceBad P s ∧ targetBad Q s v} := by
    ext u
    constructor
    · rintro ⟨⟨s,v,rfl,hv⟩,ht⟩
      exact ⟨s,v,rfl,hv,(pair_mem (targetBad Q) s v).mp ht⟩
    · rintro ⟨s,v,rfl,hv,ht⟩
      exact ⟨⟨s,v,rfl,hv⟩,⟨s,v,rfl,ht⟩⟩
  rwa [heq] at h

def crop (p : Polynomial ℕ) (x v : Word) : Word :=
  (v ++ List.replicate (p.eval x.length) false).take (p.eval x.length)
theorem crop_length (p : Polynomial ℕ) (x v : Word) : (crop p x v).length=p.eval x.length := by simp [crop]
theorem crop_same (p : Polynomial ℕ) (x v : Word) (hv : v.length=p.eval x.length) : crop p x v=v := by
  unfold crop
  rw [←hv,List.take_left]

def cropPost (p : Polynomial ℕ) (u : Word) : Word := crop p (field (field u 0) 0) (field u 1)
theorem cropPost_poly (p : Polynomial ℕ) : ComputableTidilyInPolyTime (cropPost p) encBits encBits := by
  have hx := (field_poly 0).comp (field_poly 0)
  have hv := field_poly 1
  have hp := ComputableTidilyInPolyTime.unary_eval p
  unfold cropPost crop
  fun_prop
end StudentTeacher976.Adaptivity.PromiseRefutationData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SemanticCollapseRefutationHardness
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceComputations (InFPAdvice)
open AdviceTeacherData (field field_poly)
open PromiseRefutationData

theorem uniform_advice (i : ℕ) (F : Word → Word) (hF : InFP i F) : InFPAdvice i F := by
  refine ⟨fun s => F (field s 0),0,fun _ => [],?_,?_,?_⟩
  · exact uniform_oracle_function_composition i _ F (pure_inFP i _ (field_poly 0)) hF
  · intro n
    simp
  · intro x
    simp only [field,TupleCodec.decode_tup,List.getD_cons_zero]

private theorem poly_mono (p : Polynomial ℕ) {n m : ℕ} (h : n ≤ m) : p.eval n ≤ p.eval m := by
  simp only [Polynomial.eval_eq_sum,Polynomial.sum]
  apply Finset.sum_le_sum
  intro j hj
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h j)

theorem extraction (i : ℕ) (hardness : ¬ Sigma (i+1) ⊆ DeltaPoly i)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q) :
    ∃ (R : SearchRelation) (P : RefutablePresentation i R),
      (∃ g : Student, UniformStudent i g ∧
        StudentShape P (fun m => r m+1) (fun _ => 1) g ∧
        StudentWins P (fun m => r m+1) (fun _ => 1) g) ∧
      ∀ Q : RefutablePresentation i R,
        (∃ g : Student, UniformStudent i g ∧ StudentShape Q r q g ∧ StudentWins Q r q g) →
        ∃ (U : SearchRelation) (b : Polynomial ℕ),
          {s | ∃ x y,s=tup [x,y] ∧ U x y}∈Delta i ∧
          (∀ s,∃ v,U s v) ∧
          (∀ s v,U s v → v.length ≤ b.eval s.length) ∧
          (¬∃ F : Word → Word,InFPAdvice i F ∧ ∀ s,U s (F s)) ∧
          (∀ x y z v : Word,z.length=P.refutationLength.eval x.length →
            ¬P.test x y z → U (tup [x,y,z]) v →
            v.length=Q.refutationLength.eval x.length ∧ ¬Q.test x y v) := by
  classical
  obtain ⟨R,P,hupper,hobstruction⟩ := presented_separation_under_advised_translation i hardness r q hr hq
  refine ⟨R,P,hupper,?_⟩
  intro Q hQwin
  let V : Language := {s | sourceBad P s}
  have ht : ∀ s,s∈V → ∃ v,targetBad Q s v := by
    intro s hs
    have hnR : ¬R (field s 0) (field s 1) := by
      intro hR
      exact hs.2 ((P.represents _ _).mp hR _ hs.1)
    have hn : ¬∀ v,v.length=Q.refutationLength.eval (field s 0).length → Q.test (field s 0) (field s 1) v := by
      intro h
      exact hnR ((Q.represents _ _).mpr h)
    push_neg at hn
    exact hn
  obtain ⟨E,hE⟩ := (field_poly 0).polyBounded_length.exists_polynomial
  simp only [encBits_apply] at hE
  let b := Q.refutationLength.comp E
  have hb : ∀ s v,s∈V → targetBad Q s v → v.length ≤ b.eval s.length := by
    intro s v hs hv
    dsimp only [b]
    rw [Polynomial.eval_comp,hv.1]
    exact poly_mono Q.refutationLength (hE s)
  obtain ⟨U,hU,hUt,hUb,hUs,hEq⟩ := decidable_promise_total_search_completion i V (targetBad Q)
    (sourceBad_delta P) (guarded_delta P Q) ht b hb
  have hspec (s v : Word) (hs : s∈V) (hu : U s v) : targetBad Q s v := by
    rcases (hUs s v).mp hu with h | h
    · exact h.2
    · exact (h.1 hs).elim
  refine ⟨U,b,hU,hUt,hUb,?_,?_⟩
  · rintro ⟨F,hF,hsel⟩
    apply hobstruction Q hQwin
    let G := fun s => cropPost Q.refutationLength (tup [s,F s])
    have hG : InFPAdvice i G := advised_oracle_function_composition i _ (cropPost Q.refutationLength)
      (advised_oracle_input_retention i F hF)
      (uniform_advice i _ (pure_inFP i _ (cropPost_poly Q.refutationLength)))
    have hGs (x y z : Word) : G (tup [x,y,z])=crop Q.refutationLength x (F (tup [x,y,z])) := by
      simp only [G,cropPost,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ]
    let ψ := fun x y z => G (tup [x,y,z])
    refine ⟨ψ,⟨G,hG,fun _ _ _ => rfl⟩,?_,?_⟩
    · intro x y z hz
      dsimp only [ψ]
      rw [hGs]
      exact crop_length _ _ _
    · intro x y z hz hQ
      by_cases hP : P.test x y z
      · exact hP
      · have hV : tup [x,y,z]∈V := by
          change sourceBad P (tup [x,y,z])
          simpa only [sourceBad,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ] using And.intro hz hP
        have hraw := hspec _ _ hV (hsel (tup [x,y,z]))
        have hraw' : (F (tup [x,y,z])).length=Q.refutationLength.eval x.length ∧
            ¬Q.test x y (F (tup [x,y,z])) := by
          simpa only [targetBad,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ] using hraw
        have he : ψ x y z=F (tup [x,y,z]) := by
          dsimp only [ψ]
          rw [hGs,crop_same Q.refutationLength x _ hraw'.1]
        rw [he] at hQ
        exact (hraw'.2 hQ).elim
  · intro x y z v hz hP hu
    have hV : tup [x,y,z]∈V := by
      change sourceBad P (tup [x,y,z])
      simpa only [sourceBad,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ] using And.intro hz hP
    simpa only [targetBad,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ] using hspec _ _ hV hu
end StudentTeacher976.Adaptivity.SemanticCollapseRefutationHardness
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (hardness : ¬ StudentTeacher976.Adaptivity.Sigma (i+1) ⊆ DeltaPoly i)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q) :
    ∃ (R : SearchRelation) (P : RefutablePresentation i R),
      (∃ g : Student, UniformStudent i g ∧
        StudentShape P (fun m => r m+1) (fun _ => 1) g ∧
        StudentWins P (fun m => r m+1) (fun _ => 1) g) ∧
      ∀ Q : RefutablePresentation i R,
        (∃ g : Student, UniformStudent i g ∧ StudentShape Q r q g ∧ StudentWins Q r q g) →
        ∃ (U : SearchRelation) (b : Polynomial ℕ),
          {s | ∃ x y,s=tup [x,y] ∧ U x y}∈Delta i ∧
          (∀ s,∃ v,U s v) ∧
          (∀ s v,U s v → v.length ≤ b.eval s.length) ∧
          (¬∃ F : Word → Word,InFPAdvice i F ∧ ∀ s,U s (F s)) ∧
          (∀ x y z v : Word,z.length=P.refutationLength.eval x.length →
            ¬P.test x y z → U (tup [x,y,z]) v →
            v.length=Q.refutationLength.eval x.length ∧ ¬Q.test x y v) := SemanticCollapseRefutationHardness.extraction i hardness r q hr hq
end
