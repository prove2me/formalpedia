-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.sigma_monotone_uniform_query_aggregation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T00:47:28.69217+00:00
-- url     : https://prove2.me/submissions/3e2de9c4-e60f-41ee-bd46-26696475f142

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_8c.hex_38.Thm_StudentTeacher976_Adaptivity_uniform_oracle_batch_map
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention
import Theorems.hex_7f.hex_0f.Thm_StudentTeacher976_Adaptivity_sigma_monotone_causal_oracle_reader
import Theorems.hex_51.hex_a6.Thm_StudentTeacher976_Adaptivity_uniform_word_output_polynomial_bound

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
namespace StudentTeacher976.Adaptivity.MonotoneQueryData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def fit (n : ℕ) (w : Word) : Word := (w++List.replicate n false).take n
theorem fit_length (n : ℕ) (w : Word) : (fit n w).length=n := by simp [fit]
theorem fit_same (w v : Word) : fit w.length (w++v)=w := by
  simp only [fit,List.append_assoc,List.take_left]
theorem fit_poly : ComputableTidilyInPolyTime (fun a : ℕ × Word => fit a.1 a.2)
    (encPair encUnary encBits) encBits := by
  unfold fit
  fun_prop

def select (qs : List Word) (bs : Word) : List Word := ((qs.zip bs).filter fun a => a.2).map Prod.fst
theorem select_poly : ComputableTidilyInPolyTime (fun a : List Word × Word => select a.1 a.2)
    (encPair (encList encBits) encBits) (encList encBits) := by
  have hq := ComputableTidilyInPolyTime.fst (encList encBits) encBits
  have hb := ComputableTidilyInPolyTime.bitsToList.comp
    (ComputableTidilyInPolyTime.snd (encList encBits) encBits)
  have hz := (ComputableTidilyInPolyTime.zip encBits encBool).comp (hq.prod hb)
  have ht := (ComputableTidilyInPolyTime.filter
    (ComputableTidilyInPolyTime.snd encBits encBool)).comp hz
  exact (ComputableTidilyInPolyTime.map (ComputableTidilyInPolyTime.fst encBits encBool)).comp ht

theorem select_support (L : Language) (qs : List Word) (bs : Word) (hlen : bs.length=qs.length) :
    (∀ w∈select qs bs,w∈L) ↔ List.Forall₂ (fun w b => b=true → w∈L) qs bs := by
  induction qs generalizing bs with
  | nil =>
    have he : bs=[] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst bs
    simp [select]
  | cons w qs ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have ht : bs.length=qs.length := by simpa using hlen
      have he : select (w::qs) (b::bs)=(if b then w::select qs bs else select qs bs) := by
        cases b <;> simp [select]
      rw [he,List.forall₂_cons]
      cases b with
      | false => simpa using ih bs ht
      | true =>
        constructor
        · intro h
          exact ⟨fun _ => h w (by simp), (ih bs ht).mp (fun a ha => h a (by simp [ha]))⟩
        · rintro ⟨hw,hs⟩ a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact hw rfl
          · exact (ih bs ht).mpr hs a ha

theorem truth_exists (L : Language) (qs : List Word) :
    ∃ bs : Word,List.Forall₂ (fun w b => b=true ↔ w∈L) qs bs := by
  classical
  induction qs with
  | nil => exact ⟨[],.nil⟩
  | cons w qs ih =>
    obtain ⟨bs,hbs⟩ := ih
    exact ⟨decide (w∈L)::bs,.cons (by simp) hbs⟩

theorem truth_support {L : Language} {qs : List Word} {bs : Word}
    (ht : List.Forall₂ (fun w b => b=true ↔ w∈L) qs bs) :
    List.Forall₂ (fun w b => b=true → w∈L) qs bs := by
  induction ht with
  | nil => exact .nil
  | cons h hs ih => exact .cons h.mp ih

theorem support_le_truth {L : Language} {qs : List Word} {bs ts : Word}
    (hs : List.Forall₂ (fun w b => b=true → w∈L) qs bs)
    (ht : List.Forall₂ (fun w b => b=true ↔ w∈L) qs ts) :
    List.Forall₂ (fun b t : Bool => b=true → t=true) bs ts := by
  induction hs generalizing ts with
  | nil => cases ht; exact .nil
  | cons h hs ih =>
    cases ht with
    | cons ht hts => exact .cons (fun hb => ht.mpr (h hb)) (ih hts)

def queries (u : Word) : List Word := TupleCodec.decodeTuple (field u 1)
def mask (u : Word) : Word := field (field u 0) 1
def input (u : Word) : Word := field (field u 0) 0
def bits (u : Word) : Word := fit (queries u).length (mask u)
def selected (u : Word) : List Word := select (queries u) (bits u)
def argument (u : Word) : Word := tup [input u,bits u]
theorem queries_poly : ComputableTidilyInPolyTime queries encBits (encList encBits) :=
  TupleCodec.decoder_poly.tidy.comp (field_poly 1)
theorem mask_poly : ComputableTidilyInPolyTime mask encBits encBits := (field_poly 1).comp (field_poly 0)
theorem input_poly : ComputableTidilyInPolyTime input encBits encBits := (field_poly 0).comp (field_poly 0)
theorem bits_poly : ComputableTidilyInPolyTime bits encBits encBits :=
  fit_poly.comp (((ComputableTidilyInPolyTime.length encBits).comp queries_poly).prod mask_poly)
theorem selected_poly : ComputableTidilyInPolyTime selected encBits (encList encBits) :=
  select_poly.comp (queries_poly.prod bits_poly)
theorem argument_poly : ComputableTidilyInPolyTime argument encBits encBits := by
  have hx := input_poly
  have hb := bits_poly
  unfold argument
  apply TupleCodec.encode_poly.comp
  fun_prop

def context (Q : Word → List Word) (s : Word) : Word := tup [s,tup (Q (field s 0))]
theorem selected_encoded (Q : Word → List Word) (x z : Word) :
    selected (context Q (tup [x,z]))=select (Q x) (fit (Q x).length z) := by
  simp [selected,bits,queries,mask,context,field,TupleCodec.decode_tup]
theorem argument_encoded (Q : Word → List Word) (x z : Word) :
    argument (context Q (tup [x,z]))=tup [x,fit (Q x).length z] := by
  simp [argument,input,bits,queries,mask,context,field,TupleCodec.decode_tup]

theorem count_bound (qs : List Word) : qs.length ≤ (tup qs).length := by
  induction qs with
  | nil => simp
  | cons w qs ih =>
    have he : (tup (w::qs)).length=2*w.length+2+(tup qs).length := by
      change (w.flatMap (fun b => [true,b])++[false,false]++tup qs).length=_
      have hh : (w.flatMap (fun b => [true,b])).length=2*w.length := by simp [Nat.mul_comm]
      simp only [List.length_append,List.length_cons,List.length_nil]
      rw [hh]
    rw [he,List.length_cons]
    omega
end StudentTeacher976.Adaptivity.MonotoneQueryData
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

def finiteOracle (qs : List Word) (a : Word) (w : Word) : Bool :=
  (MonotoneQueryData.select qs a).any (fun v => v==w)
theorem finiteOracle_spec (qs : List Word) (a w : Word) :
    finiteOracle qs a w=true ↔ w∈MonotoneQueryData.select qs a := by
  simp [finiteOracle,List.any_eq_true,beq_iff_eq]
def coherent (qs : List Word) (a : Word) : Bool :=
  (qs.zip a).all (fun z => z.2==finiteOracle qs a z.1)
theorem coherent_spec (qs : List Word) (a : Word) (hlen : qs.length=a.length) :
    coherent qs a=true ↔ List.Forall₂ (fun w b => b=finiteOracle qs a w) qs a := by
  rw [List.forall₂_iff_zip]
  simp only [coherent,List.all_eq_true,beq_iff_eq]
  exact ⟨fun h => ⟨hlen,fun hm => h _ hm⟩,fun h z hz => h.2 hz⟩

theorem trace_coherent (G : Word → Word) (O : Word → Bool) (x : Word) (n : ℕ) :
    coherent (queries G x (answers G O x n)) (answers G O x n)=true := by
  let qs := queries G x (answers G O x n)
  let a := answers G O x n
  have h := actual_trace G O x n
  apply (coherent_spec qs a (queries_length _ _ _)).mpr
  apply List.forall₂_of_length_eq_of_get h.length_eq
  intro t hq ha
  have hpair := h.get hq ha
  have hz : ((qs.get ⟨t,hq⟩),(a.get ⟨t,ha⟩))∈qs.zip a := by
    apply List.mem_iff_getElem.mpr
    refine ⟨t,by simpa only [List.length_zip,lt_min_iff] using And.intro hq ha,?_⟩
    simp
  by_cases hb : a.get ⟨t,ha⟩=true
  · rw [hb]
    symm
    apply (finiteOracle_spec qs a _).mpr
    apply List.mem_map.mpr
    exact ⟨_,List.mem_filter.mpr ⟨hz,hb⟩,rfl⟩
  · have haf : a.get ⟨t,ha⟩=false := Bool.eq_false_iff.mpr hb
    rw [haf]
    symm
    apply Bool.eq_false_iff.mpr
    intro hm
    obtain ⟨z,hz',he⟩ := List.mem_map.mp ((finiteOracle_spec qs a _).mp hm)
    obtain ⟨hz',hb'⟩ := List.mem_filter.mp hz'
    have hs := List.forall₂_zip h hz'
    change z.2=O z.1 at hs
    have heO : O (qs.get ⟨t,hq⟩)=true := by rw [←he,←hs]; exact hb'
    exact hb (hpair.trans heO)

theorem trace_from_coherent (G : Word → Word) (x a : Word)
    (hc : coherent (queries G x a) a=true) :
    answers G (finiteOracle (queries G x a) a) x a.length=a := by
  apply answers_of_trace
  have h := (coherent_spec _ _ (queries_length _ _ _)).mp hc
  intro t ht
  have hq : t<(queries G x a).length := by simpa [queries_length]
  have hp := h.get hq ht
  change a[t]=finiteOracle (queries G x a) a ((queries G x a)[t]) at hp
  rw [List.getD_eq_getElem _ _ ht,←queries_get _ _ _ _ ht,List.getD_eq_getElem _ _ hq]
  exact hp

def arguments (s : Word) : List Word :=
  (List.range (field s 1).length).map (fun t =>
    tup [field s 0,List.replicate t true,(field s 1).take t])
theorem arguments_poly : ComputableTidilyInPolyTime arguments encBits (encList encBits) := by
  have hx := field_poly 0
  have ha := field_poly 1
  have hn : ComputableTidilyInPolyTime (fun s : Word => (field s 1).length) encBits encUnary := by fun_prop
  have hr := ComputableTidilyInPolyTime.range.comp hn
  have hm : ComputableTidilyInPolyTime (fun z : Word × ℕ =>
      tup [field z.1 0,List.replicate z.2 true,(field z.1 1).take z.2])
      (encPair encBits encUnary) encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  unfold arguments
  exact ComputableTidilyInPolyTime.mapWith hm ComputableTidilyInPolyTime.id' hr

theorem queries_uniform (i : ℕ) (G : Word → Word) (hG : InFP i G) :
    InFP i (fun s => tup (queries G (field s 0) (field s 1))) := by
  obtain ⟨M,hM,hs⟩ := uniform_oracle_batch_map i G hG
  have h := uniform_oracle_function_composition i _ M
    (pure_inFP i _ (TupleCodec.encode_poly.comp arguments_poly)) hM
  have he : (fun s => M (tup (arguments s)))=
      (fun s => tup (queries G (field s 0) (field s 1))) := by
    funext s
    rw [hs]
    simp only [arguments,queries,query,List.map_map,Function.comp_def]
  change InFP i (fun s => M (tup (arguments s))) at h
  rwa [he] at h

theorem coherent_poly : ComputableTidilyInPolyTime (fun z : List Word × Word => coherent z.1 z.2)
    (encPair (encList encBits) encBits) encBool := by
  have hs := MonotoneQueryData.select_poly
  have hq := ComputableTidilyInPolyTime.fst (encList encBits) encBits
  have ha := ComputableTidilyInPolyTime.bitsToList.comp
    (ComputableTidilyInPolyTime.snd (encList encBits) encBits)
  have hz := (ComputableTidilyInPolyTime.zip encBits encBool).comp (hq.prod ha)
  have ht : ComputableTidilyInPolyTime (fun z : (List Word × Word) × (Word × Bool) =>
      z.2.2==finiteOracle z.1.1 z.1.2 z.2.1)
      (encPair (encPair (encList encBits) encBits) (encPair encBits encBool)) encBool := by
    have hm : ComputableTidilyInPolyTime (fun z : (List Word × Word) × (Word × Bool) =>
        finiteOracle z.1.1 z.1.2 z.2.1)
        (encPair (encPair (encList encBits) encBits) (encPair encBits encBool)) encBool := by
      have hl := hs.comp (ComputableTidilyInPolyTime.fst (encPair (encList encBits) encBits) (encPair encBits encBool))
      have hw : ComputableTidilyInPolyTime (fun z : (List Word × Word) × (Word × Bool) => z.2.1)
          (encPair (encPair (encList encBits) encBits) (encPair encBits encBool)) encBits := by fun_prop
      have he : ComputableTidilyInPolyTime (fun z : Word × Word => z.2==z.1)
          (encPair encBits encBits) encBool := by fun_prop
      exact ComputableTidilyInPolyTime.anyWithEncoding he hw hl
    fun_prop
  unfold coherent
  exact ComputableTidilyInPolyTime.allWithEncoding ht ComputableTidilyInPolyTime.id' hz

end StudentTeacher976.Adaptivity.CausalPositiveReaderData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.MonotoneQueryCausalConnection
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open CausalPositiveReaderData

def ctx (Q : Word → List Word) (s : Word) : Word := tup [s,tup (Q (field s 0))]
def qs (u : Word) : List Word := TupleCodec.decodeTuple (field u 1)
def index (u : Word) : ℕ := (field (field u 0) 1).length
def queryPost (u : Word) : Word := (qs u).getD (index u) []
def flagPost (u : Word) : Word :=
  tup [field (field u 0) 0,(field (field u 0) 1).take (qs u).length]
def program (Q : Word → List Word) (s : Word) : Word := queryPost (ctx Q s)
def flagProgram (Q : Word → List Word) (F : Word → Word) (s : Word) : Word := F (flagPost (ctx Q s))

theorem queryPost_poly : ComputableTidilyInPolyTime queryPost encBits encBits := by
  have hq := TupleCodec.decoder_poly.tidy.comp (field_poly 1)
  have hn : ComputableTidilyInPolyTime index encBits encUnary := by
    have h := (field_poly 1).comp (field_poly 0)
    unfold index
    fun_prop
  exact (ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) []).comp (hq.prod hn)
theorem flagPost_poly : ComputableTidilyInPolyTime flagPost encBits encBits := by
  have hq := TupleCodec.decoder_poly.tidy.comp (field_poly 1)
  have hn := (ComputableTidilyInPolyTime.length encBits).comp hq
  have hx := (field_poly 0).comp (field_poly 0)
  have ha := (field_poly 1).comp (field_poly 0)
  unfold flagPost qs
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem ctx_uniform (i : ℕ) (Q : Word → List Word) (hQ : InFP i (fun x => tup (Q x))) :
    InFP i (ctx Q) :=
  uniform_oracle_input_retention i _ (uniform_oracle_function_composition i _ _
    (pure_inFP i _ (field_poly 0)) hQ)
theorem program_uniform (i : ℕ) (Q : Word → List Word) (hQ : InFP i (fun x => tup (Q x))) :
    InFP i (program Q) := uniform_oracle_function_composition i (ctx Q) queryPost (ctx_uniform i Q hQ)
      (pure_inFP i queryPost queryPost_poly)
theorem flagProgram_uniform (i : ℕ) (Q : Word → List Word) (hQ : InFP i (fun x => tup (Q x)))
    (F : Word → Word) (hF : InFP i F) : InFP i (flagProgram Q F) :=
  uniform_oracle_function_composition i _ F (uniform_oracle_function_composition i _ _
    (ctx_uniform i Q hQ) (pure_inFP i _ flagPost_poly)) hF

theorem query_program (Q : Word → List Word) (x : Word) (t : ℕ) (a : Word) :
    query (program Q) x t a=(Q x).getD t [] := by
  simp [query,program,queryPost,qs,index,ctx,field,TupleCodec.decode_tup]
theorem flag_program (Q : Word → List Word) (F : Word → Word) (x a : Word) :
    flagProgram Q F (tup [x,a])=F (tup [x,a.take (Q x).length]) := by
  simp [flagProgram,flagPost,qs,ctx,field,TupleCodec.decode_tup]

theorem reader_mono (Q : Word → List Word) (A B : Word → Bool)
    (hAB : ∀ w,A w=true → B w=true) (x : Word) (n : ℕ) :
    List.Forall₂ (fun a b : Bool => a=true → b=true)
      (answers (program Q) A x n) (answers (program Q) B x n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [answers_succ,answers_succ,query_program,query_program]
    exact List.rel_append ih (.cons (hAB _) .nil)

theorem reader_truth (Q : Word → List Word) (O : Word → Bool) (x : Word) (n : ℕ)
    (hn : (Q x).length≤n) :
    List.Forall₂ (fun w b => b=true ↔ O w=true) (Q x)
      ((answers (program Q) O x n).take (Q x).length) := by
  have hlen : ((answers (program Q) O x n).take (Q x).length).length=(Q x).length := by
    simp only [List.length_take,answers_length,Nat.min_eq_left hn]
  apply List.forall₂_of_length_eq_of_get hlen.symm
  intro t hq ha
  have ht : t<n := lt_of_lt_of_le hq hn
  have h := actual_trace (program Q) O x n
  have har : t<(answers (program Q) O x n).length := by simpa [answers_length]
  have hqr : t<(queries (program Q) x (answers (program Q) O x n)).length := by
    simpa [queries_length,answers_length]
  have hp := h.get hqr har
  change (answers (program Q) O x n)[t]=
    O ((queries (program Q) x (answers (program Q) O x n))[t]) at hp
  have he := queries_get (program Q) x (answers (program Q) O x n) t har
  rw [query_program,List.getD_eq_getElem _ _ hqr,List.getD_eq_getElem _ _ hq] at he
  rw [he] at hp
  change ((answers (program Q) O x n).take (Q x).length)[t]=true ↔ O ((Q x)[t])=true
  simpa only [List.getElem_take,hp]

private theorem truth_unique {L : Language} {qs : List Word} {a b : Word}
    (ha : List.Forall₂ (fun w bit => bit=true ↔ w∈L) qs a)
    (hb : List.Forall₂ (fun w bit => bit=true ↔ w∈L) qs b) : a=b := by
  induction ha generalizing b with
  | nil => cases hb; rfl
  | @cons w a qs rest h hs ih =>
    cases hb with
    | cons h' hs' =>
      rename_i bit rest'
      have he : a=bit := by
        cases a <;> cases bit <;> simp_all
      exact congrArg₂ List.cons he (ih hs')

theorem closure (i : ℕ) (L : Language) (hL : L∈Sigma (i+1))
    (Q : Word → List Word) (hQ : InFP i (fun x => tup (Q x)))
    (F : Word → Word) (hF : InFP i F)
    (hmono : ∀ (x a b : Word),a.length=(Q x).length → b.length=(Q x).length →
      List.Forall₂ (fun u v : Bool => u=true → v=true) a b →
      (F (tup [x,a])).headD false=true → (F (tup [x,b])).headD false=true) :
    {x : Word | ∃ bs : Word,
      List.Forall₂ (fun w b => b=true ↔ w∈L) (Q x) bs ∧
      (F (tup [x,bs])).headD false=true}∈Sigma (i+1) := by
  classical
  obtain ⟨p,hp⟩ := uniform_word_output_polynomial_bound hQ
  have hcount : ∀ x,(Q x).length≤p.eval x.length := fun x =>
    (MonotoneQueryData.count_bound (Q x)).trans (hp x)
  let O : Word → Bool := fun w => decide (w∈L)
  have hO : {w : Word | O w=true}∈Sigma (i+1) := by simpa [O] using hL
  have hmon : ∀ (A B : Word → Bool),(∀ w,A w=true → B w=true) → ∀ x : Word,
      (flagProgram Q F (tup [x,answers (program Q) A x (p.eval x.length)])).headD false=true →
      (flagProgram Q F (tup [x,answers (program Q) B x (p.eval x.length)])).headD false=true := by
    intro A B hAB x
    rw [flag_program,flag_program]
    apply hmono x _ _
    · simp only [List.length_take,answers_length,Nat.min_eq_left (hcount x)]
    · simp only [List.length_take,answers_length,Nat.min_eq_left (hcount x)]
    · exact List.forall₂_take _ (reader_mono Q A B hAB x _)
  have h := sigma_monotone_causal_oracle_reader i O hO (program Q) (flagProgram Q F)
    (program_uniform i Q hQ) (flagProgram_uniform i Q hQ F hF) p hmon
  change {x : Word | (flagProgram Q F (tup [x,answers (program Q) O x (p.eval x.length)])).headD false=true}
    ∈Sigma (i+1) at h
  have heq : {x : Word | (flagProgram Q F (tup [x,answers (program Q) O x (p.eval x.length)])).headD false=true}=
      {x : Word | ∃ bs : Word,List.Forall₂ (fun w b => b=true ↔ w∈L) (Q x) bs ∧
        (F (tup [x,bs])).headD false=true} := by
    ext x
    have ht := reader_truth Q O x (p.eval x.length) (hcount x)
    have htL : List.Forall₂ (fun w b => b=true ↔ w∈L) (Q x)
        ((answers (program Q) O x (p.eval x.length)).take (Q x).length) := by simpa [O] using ht
    simp only [Set.mem_setOf_eq]
    rw [flag_program]
    constructor
    · exact fun ha => ⟨_,htL,ha⟩
    · rintro ⟨bs,hbs,ha⟩
      rwa [truth_unique htL hbs]
  rwa [heq] at h

end StudentTeacher976.Adaptivity.MonotoneQueryCausalConnection
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (L : Language) (hL : L∈StudentTeacher976.Adaptivity.Sigma (i+1))
    (Q : Word → List Word) (hQ : InFP i (fun x => tup (Q x)))
    (F : Word → Word) (hF : InFP i F)
    (hmono : ∀ (x a b : Word),a.length=(Q x).length → b.length=(Q x).length →
      List.Forall₂ (fun u v : Bool => u=true → v=true) a b →
      (F (tup [x,a])).headD false=true → (F (tup [x,b])).headD false=true) :
    {x : Word | ∃ bs : Word,
      List.Forall₂ (fun w b => b=true ↔ w∈L) (Q x) bs ∧
      (F (tup [x,bs])).headD false=true}∈StudentTeacher976.Adaptivity.Sigma (i+1) := MonotoneQueryCausalConnection.closure i L hL Q hQ F hF hmono
end
