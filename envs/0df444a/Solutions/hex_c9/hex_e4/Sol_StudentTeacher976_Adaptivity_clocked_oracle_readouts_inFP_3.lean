-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.clocked_oracle_readouts_inFP
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:02:12.776134+00:00
-- url     : https://prove2.me/submissions/9ee943fc-0bda-4662-b819-3acce4bf799e

import Definitions.hex_0e.hex_a1.Def_StudentTeacher976_Adaptivity_OracleProtocol
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Theorems.hex_b6.hex_92.Thm_StudentTeacher976_Adaptivity_oracle_protocol_machine
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Theorems.hex_b6.hex_d6.Thm_StudentTeacher976_Adaptivity_native_causal_transducer_answer_certificate
import Theorems.hex_e9.hex_4a.Thm_StudentTeacher976_Adaptivity_uniform_bounded_oracle_iteration
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.PrimitiveOracleLookup
open QAdvFew.PoQOracle Turing.MultiTapeTM QAdvFew.PoQOracle.OTM.FiniteControl

def stored (w : Word) : Word := (frames (w.drop 3)).tail.headD []
def cpu (w : Word) : Word :=
  if w.headD false then OracleDriver.record true (w.getD 2 false) [] [w.getD 2 false]
  else if (w.drop 1).headD false then stored w
  else OracleDriver.record false false (w.drop 2) []
theorem stored_poly : ComputableTidilyInPolyTime stored encBits encBits := by
  have hf := computableInDegree_frames.computableInPolyTime.tidy
  unfold stored
  apply (ComputableTidilyInPolyTime.headD (encA := encBits) (encL := encList encBits) []).comp
  apply (ComputableTidilyInPolyTime.tail (encA := encBits) (encL := encList encBits)).comp
  apply hf.comp
  fun_prop
theorem record_poly : ComputableTidilyInPolyTime
    (fun z : Bool × Bool × Word × Word => OracleDriver.record z.1 z.2.1 z.2.2.1 z.2.2.2)
    (encPair encBool (encPair encBool (encPair encBits encBits))) encBits := by
  have hf : ComputableTidilyInPolyTime frame encBits encBits :=
    ComputableTidilyInPolyTime.of_linear (ComputableTidilyInLinearTimeAndSpace.of_frame (fun _ => rfl))
  unfold OracleDriver.record
  fun_prop
theorem cpu_poly : ComputableTidilyInPolyTime cpu encBits encBits := by
  have hr := record_poly
  have hs := stored_poly
  unfold cpu
  fun_prop
private theorem frames_two (q s : Word) : frames (frame q++frame s)=[q,s] := by
  rw [frames_frame_append]
  have h := frames_frame_append s []
  simp only [List.append_nil,frames_nil] at h
  rw [h]
theorem trace (O : Oracle) (x : Word) :
    OracleDriver.Trace cpu O ((4*Polynomial.X+20).eval x.length)
      (OracleDriver.shifted x) [O x] 1 := by
  have hinitial : (OracleDriver.shifted x).length≤(4*Polynomial.X+20).eval x.length := by
    simp [OracleDriver.shifted]
    omega
  have hrecord (done answer : Bool) (q s : Word) :
      (OracleDriver.record done answer q s).length=2*q.length+2*s.length+5 := by
    simp [OracleDriver.record,length_frame]
    omega
  apply OracleDriver.Trace.query (OracleDriver.shifted x) false x [] [O x] 0 hinitial
  · rw [hrecord]
    simp
    omega
  · simp [cpu,OracleDriver.shifted]
  · apply OracleDriver.Trace.done (OracleDriver.record false (O x) x []) (O x) [] [O x] [O x]
    · rw [hrecord]
      simp
      omega
    · rw [hrecord]
      simp
    · simp [cpu,OracleDriver.record]
    · change (frames (frame ([] : Word)++frame [O x])).tail.headD []=[O x]
      rw [frames_two]
      rfl

theorem uniform (i : ℕ) (O : Oracle) (hO : {w : Word | O w=true}∈Sigma i) :
    InFP i (fun w => [O w]) := by
  obtain ⟨M,hM⟩ := oracle_protocol_machine cpu (ComputableInPolyTime.of_tidy cpu_poly)
  obtain ⟨p,hp⟩ := hM O (fun w => [O w]) 1 (4*Polynomial.X+20)
    (fun x => ⟨1,by simp,trace O x⟩)
  exact ⟨O,M,p,hO,fun x => ⟨by rw [(hp x).1];rfl,(hp x).2⟩⟩

end StudentTeacher976.Adaptivity.PrimitiveOracleLookup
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
namespace StudentTeacher976.Adaptivity.CausalPositiveReaderData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def query (G : Word → Word) (x : Word) (t : ℕ) (a : Word) : Word :=
  G (tup [x,List.replicate t true,a])
def answers (G : Word → Word) (O : Word → Bool) (x : Word) (n : ℕ) : Word :=
  (List.range n).foldl (fun a t => a++[O (query G x t a)]) []
theorem answers_zero (G : Word → Word) (O : Word → Bool) (x : Word) :
    answers G O x 0=[] := rfl
theorem answers_succ (G : Word → Word) (O : Word → Bool) (x : Word) (n : ℕ) :
    answers G O x (n+1)=answers G O x n++[O (query G x n (answers G O x n))] := by
  simp only [answers,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
theorem answers_length (G : Word → Word) (O : Word → Bool) (x : Word) (n : ℕ) :
    (answers G O x n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [answers_succ,List.length_append,List.length_cons,List.length_nil,ih]

def queries (G : Word → Word) (x a : Word) : List Word :=
  (List.range a.length).map (fun t => query G x t (a.take t))
theorem queries_length (G : Word → Word) (x a : Word) : (queries G x a).length=a.length := by
  simp [queries]
theorem queries_get (G : Word → Word) (x a : Word) (t : ℕ) (ht : t<a.length) :
    (queries G x a).getD t []=query G x t (a.take t) := by
  rw [List.getD_eq_getElem _ _ (by simpa [queries] using ht)]
  simp [queries]

theorem answers_of_trace (G : Word → Word) (O : Word → Bool) (x a : Word)
    (hc : ∀ t<a.length,a.getD t false=O (query G x t (a.take t))) :
    answers G O x a.length=a := by
  have hp : ∀ n≤a.length,answers G O x n=a.take n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      have ht : n<a.length := by omega
      rw [answers_succ,ih (by omega),List.take_succ_eq_append_getElem ht]
      have he := hc n ht
      rw [List.getD_eq_getElem _ _ ht] at he
      rw [←he]
  simpa using hp a.length le_rfl

theorem answers_take (G : Word → Word) (O : Word → Bool) (x : Word) (n t : ℕ) (ht : t≤n) :
    (answers G O x n).take t=answers G O x t := by
  induction n with
  | zero =>
    have h0 : t=0 := by omega
    subst t
    rfl
  | succ n ih =>
    by_cases h : t≤n
    · rw [answers_succ,List.take_append_of_le_length (by simpa [answers_length] using h),ih h]
    · have : t=n+1 := by omega
      subst t
      simp [answers_length]

theorem actual_trace (G : Word → Word) (O : Word → Bool) (x : Word) (n : ℕ) :
    List.Forall₂ (fun w b => b=O w) (queries G x (answers G O x n)) (answers G O x n) := by
  apply List.forall₂_of_length_eq_of_get (queries_length _ _ _)
  intro t hq ha
  have ht : t<n := by simpa [answers_length] using ha
  have hp := answers_take G O x n (t+1) (by omega)
  rw [answers_succ] at hp
  have hb : (answers G O x n).getD t false=O (query G x t (answers G O x t)) := by
    have hh := congrArg (fun w : Word => w.getD t false) hp
    simpa [List.getD,List.getElem?_take,List.getElem?_append,answers_length] using hh
  have hquery := queries_get G x (answers G O x n) t (by simpa [answers_length])
  rw [answers_take G O x n t (by omega)] at hquery
  change (answers G O x n)[t]=O ((queries G x (answers G O x n))[t])
  simpa only [List.getD_eq_getElem _ _ hq,List.getD_eq_getElem _ _ ha,hquery] using
    (hb.trans (congrArg O hquery.symm))


end StudentTeacher976.Adaptivity.CausalPositiveReaderData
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
namespace StudentTeacher976.Adaptivity.CausalCertificateReadoutsConnection
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open CausalPositiveReaderData (answers answers_length answers_succ actual_trace queries queries_get queries_length query)

def argument (s : Word) : Word := tup [field s 0,List.replicate (field s 1).length true,field s 1]
def finish (u : Word) : Word :=
  tup [field (field u 0) 0,field (field u 0) 1++[(field u 1).headD false]]
def step (Q : Word → Word) (O : Oracle) (s : Word) : Word :=
  tup [field s 0,field s 1++[O (Q (argument s))]]
def prep (p : Polynomial ℕ) (x : Word) : ℕ × Word := (p.eval x.length,tup [x,[]])
theorem argument_poly : ComputableTidilyInPolyTime argument encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  unfold argument
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem finish_poly : ComputableTidilyInPolyTime finish encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  unfold finish
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem prep_poly (p : Polynomial ℕ) : ComputableTidilyInPolyTime (prep p)
    encBits (encPair encUnary encBits) := by
  have hn := (ComputableTidilyInPolyTime.unary_eval p).comp ComputableTidilyInPolyTime.length_bits
  have hs : ComputableTidilyInPolyTime (fun x : Word => tup [x,[]]) encBits encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  exact hn.prod hs
theorem step_uniform (i : ℕ) (O : Oracle) (hO : {w : Word | O w=true}∈Sigma i)
    (Q : Word → Word) (hQ : ComputableTidilyInPolyTime Q encBits encBits) : InFP i (step Q O) := by
  have harg := uniform_oracle_function_composition i argument Q
    (pure_inFP i _ argument_poly) (pure_inFP i Q hQ)
  have hlookup := uniform_oracle_function_composition i _ (fun w => [O w]) harg
    (PrimitiveOracleLookup.uniform i O hO)
  have h := uniform_oracle_function_composition i _ finish
    (uniform_oracle_input_retention i _ hlookup) (pure_inFP i _ finish_poly)
  change InFP i (fun s => tup [field s 0,field s 1++[O (Q (argument s))]])
  simpa only [finish,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,List.headD_cons] using h

theorem step_encoded (Q : Word → Word) (O : Oracle) (x a : Word) :
    step Q O (tup [x,a])=tup [x,a++[O (query Q x a.length a)]] := by
  simp [step,argument,query,field,TupleCodec.decode_tup]
theorem iterate_encoded (Q : Word → Word) (O : Oracle) (x : Word) (n : ℕ) :
    (step Q O)^[n] (tup [x,[]])=tup [x,answers Q O x n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,step_encoded,answers_length,answers_succ]

theorem pair_length (x a : Word) : (tup [x,a]).length=2*x.length+2*a.length+4 := by
  have hf (w : Word) : (w.flatMap (fun b => [true,b])).length=2*w.length := by simp [Nat.mul_comm]
  change (x.flatMap (fun b => [true,b])++[false,false]++
    (a.flatMap (fun b => [true,b])++[false,false]++[])).length=_
  simp only [List.length_append,List.length_cons,List.length_nil,hf]
  omega
theorem answers_uniform (i : ℕ) (O : Oracle) (hO : {w : Word | O w=true}∈Sigma i)
    (Q : Word → Word) (hQ : ComputableTidilyInPolyTime Q encBits encBits) (p : Polynomial ℕ) :
    InFP i (fun x => tup [x,answers Q O x (p.eval x.length)]) := by
  have h := uniform_bounded_oracle_iteration i (step Q O) (step_uniform i O hO Q hQ)
    (prep p) (prep_poly p) (2*Polynomial.X+2*p+4) (by
      intro x j hj
      change ((step Q O)^[j] (tup [x,[]])).length≤_
      rw [iterate_encoded,pair_length,answers_length]
      change j≤p.eval x.length at hj
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
      omega)
  have he : (fun x => (step Q O)^[(prep p x).1] (prep p x).2)=
      (fun x => tup [x,answers Q O x (p.eval x.length)]) := by
    funext x
    exact iterate_encoded Q O x _
  rwa [he] at h

theorem coherent_answers (Q : Word → Word)
    (hcausal : ∀ (x a : Word) (t : ℕ),Q (tup [x,List.replicate t true,a])=
      Q (tup [x,List.replicate t true,a.take t])) (O : Oracle) (x : Word) (n : ℕ) :
    ∀ t<n,(answers Q O x n).getD t false=
      O (Q (tup [x,List.replicate t true,answers Q O x n])) := by
  intro t ht
  let a := answers Q O x n
  have ha : t<a.length := by simpa [a,answers_length]
  have hq : t<(queries Q x a).length := by simpa [queries_length]
  have hp := (actual_trace Q O x n).get hq ha
  change a[t]=O ((queries Q x a)[t]) at hp
  have he := queries_get Q x a t ha
  change (queries Q x a).getD t []=Q (tup [x,List.replicate t true,a.take t]) at he
  rw [←hcausal x a t,List.getD_eq_getElem _ _ hq] at he
  rw [he] at hp
  change a.getD t false=O (Q (tup [x,List.replicate t true,a]))
  rwa [List.getD_eq_getElem _ _ ha]

theorem readouts (i : ℕ) (O : Oracle) (hO : {q : Word | O q=true}∈Sigma i)
    (M : OTM) (p : Polynomial ℕ) :
    InFP i (fun x => [(M.result O x (p.eval x.length)).getD false]) ∧
    InFP i (fun x => M.output O x (p.eval x.length)) := by
  obtain ⟨Q,D,U,hQ,hD,hU,hcausal,hex,hread⟩ := native_causal_transducer_answer_certificate M p
  have hA := answers_uniform i O hO Q hQ p
  have hs (x : Word) := hread O x (answers Q O x (p.eval x.length))
    (coherent_answers Q hcausal O x _)
  have heD : (fun x => D (tup [x,answers Q O x (p.eval x.length)]))=
      (fun x => [(M.result O x (p.eval x.length)).getD false]) := funext (fun x => (hs x).1)
  have heU : (fun x => U (tup [x,answers Q O x (p.eval x.length)]))=
      (fun x => M.output O x (p.eval x.length)) := funext (fun x => (hs x).2)
  constructor
  · have h := uniform_oracle_function_composition i _ D hA (pure_inFP i D hD)
    rwa [heD] at h
  · have h := uniform_oracle_function_composition i _ U hA (pure_inFP i U hU)
    rwa [heU] at h

end StudentTeacher976.Adaptivity.CausalCertificateReadoutsConnection
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (O : Oracle)
    (hO : {q : Word | O q = true} ∈ StudentTeacher976.Adaptivity.Sigma i)
    (M : OTM) (p : Polynomial ℕ) :
    InFP i (fun x => [(M.result O x (p.eval x.length)).getD false]) ∧
    InFP i (fun x => M.output O x (p.eval x.length)) := CausalCertificateReadoutsConnection.readouts i O hO M p
end
