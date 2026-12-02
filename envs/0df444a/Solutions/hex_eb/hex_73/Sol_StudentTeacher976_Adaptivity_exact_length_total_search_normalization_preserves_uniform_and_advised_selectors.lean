-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.exact_length_total_search_normalization_preserves_uniform_and_advised_selectors
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T16:50:44.876654+00:00
-- url     : https://prove2.me/submissions/6f42eb33-a2b6-45f6-bf8f-e9fa8c0a41d9

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_4e.hex_a6.Thm_StudentTeacher976_Adaptivity_delta_uniform_guarded_preimage
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention
import Theorems.hex_1f.hex_23.Thm_StudentTeacher976_Adaptivity_advised_oracle_input_retention
import Theorems.hex_9d.hex_57.Thm_StudentTeacher976_Adaptivity_advised_oracle_function_composition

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
namespace StudentTeacher976.Adaptivity.AuxiliaryData
open QAdvFew.PoQOracle Turing.MultiTapeTM
 theorem leading_true_length (w : Word) : (w.takeWhile id).length = w.idxOf false := by
   induction w with
   | nil => rfl
   | cons b w ih => cases b <;> simp [ih]

 theorem first_false_poly : ComputableTidilyInPolyTime (fun w : Word => w.idxOf false) encBits encUnary := by
   have hw := (bits_encList_polyTime encBool).1.tidy
   exact (ComputableTidilyInPolyTime.idxOf encBool).comp (hw.prod (ComputableTidilyInPolyTime.const false))


end StudentTeacher976.Adaptivity.AuxiliaryData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CertifiedReply
open QAdvFew.PoQOracle Turing.MultiTapeTM

 noncomputable def width (p b c : Polynomial ℕ) : Polynomial ℕ := p+2*b+c
 def old (p : Polynomial ℕ) (x z : Word) : Word := z.take (p.eval x.length)
 def index (p b : Polynomial ℕ) (x z : Word) : ℕ :=
   (((z.drop (p.eval x.length)).take (b.eval x.length)).takeWhile id).length
 def answer (p b : Polynomial ℕ) (x z : Word) : Word :=
   (z.drop (p.eval x.length+b.eval x.length)).take (index p b x z)
 def cert (p b c : Polynomial ℕ) (x z : Word) : Word :=
   (z.drop (p.eval x.length+2*b.eval x.length)).take (c.eval x.length)
 def code (b : Polynomial ℕ) (x z a v : Word) : Word :=
   z ++ (List.replicate a.length true ++ List.replicate (b.eval x.length-a.length) false) ++
     (a ++ List.replicate (b.eval x.length-a.length) false) ++ v

 theorem index_le (p b : Polynomial ℕ) (x z : Word) : index p b x z≤b.eval x.length := by
   unfold index
   rw [AuxiliaryData.leading_true_length]
   exact le_trans (List.idxOf_le_length) (List.length_take_le _ _)
 theorem answer_le (p b : Polynomial ℕ) (x z : Word) : (answer p b x z).length≤b.eval x.length := by
   exact le_trans (List.length_take_le _ _) (index_le p b x z)
 theorem old_length (p b c : Polynomial ℕ) (x z : Word) (hz : z.length=(width p b c).eval x.length) :
     (old p x z).length=p.eval x.length := by
   simp only [old,List.length_take]
   rw [Nat.min_eq_left]
   simp only [width,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat] at hz
   omega
 theorem code_length (p b c : Polynomial ℕ) (x z a v : Word)
     (hz : z.length=p.eval x.length) (ha : a.length≤b.eval x.length) (hv : v.length=c.eval x.length) :
     (code b x z a v).length=(width p b c).eval x.length := by
   simp only [code,List.length_append,List.length_replicate,hz,hv,width,
     Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat]
   omega
 theorem old_code (p b : Polynomial ℕ) (x z a v : Word) (hz : z.length=p.eval x.length) :
     old p x (code b x z a v)=z := by
   unfold old code
   rw [← hz]
   simp [List.take_append]
 theorem index_code (p b : Polynomial ℕ) (x z a v : Word)
     (hz : z.length=p.eval x.length) (ha : a.length≤b.eval x.length) :
     index p b x (code b x z a v)=a.length := by
   let u := List.replicate a.length true ++ List.replicate (b.eval x.length-a.length) false
   have hu : u.length=b.eval x.length := by simp [u]; omega
   have hcode : code b x z a v=z ++ (u ++ ((a ++ List.replicate (b.eval x.length-a.length) false) ++ v)) := by
     simp [code,u,List.append_assoc]
   unfold index
   rw [hcode,← hz,List.drop_left,← hu,List.take_left]
   have ht : u.takeWhile id=List.replicate a.length true := by
     unfold u
     rw [List.takeWhile_append_of_pos]
     · simp
     · intro t ht
       simp [(List.mem_replicate.mp ht).2]
   rw [ht,List.length_replicate]
 theorem answer_code (p b : Polynomial ℕ) (x z a v : Word)
     (hz : z.length=p.eval x.length) (ha : a.length≤b.eval x.length) :
     answer p b x (code b x z a v)=a := by
   let u := List.replicate a.length true ++ List.replicate (b.eval x.length-a.length) false
   have hu : u.length=b.eval x.length := by simp [u]; omega
   have hcode : code b x z a v=(z ++ u) ++ (a ++ (List.replicate (b.eval x.length-a.length) false ++ v)) := by
     simp [code,u,List.append_assoc]
   unfold answer
   rw [index_code p b x z a v hz ha,hcode,← hz,← hu,← List.length_append,List.drop_left,List.take_left]
 theorem cert_code (p b c : Polynomial ℕ) (x z a v : Word)
     (hz : z.length=p.eval x.length) (ha : a.length≤b.eval x.length) (hv : v.length=c.eval x.length) :
     cert p b c x (code b x z a v)=v := by
   let u := List.replicate a.length true ++ List.replicate (b.eval x.length-a.length) false
   let av := a ++ List.replicate (b.eval x.length-a.length) false
   have hu : u.length=b.eval x.length := by simp [u]; omega
   have hav : av.length=b.eval x.length := by simp [av]; omega
   have hlen : (z ++ u ++ av).length=p.eval x.length+2*b.eval x.length := by
     simp [hz,hu,hav]; omega
   have hcode : code b x z a v=(z ++ u ++ av) ++ v := by simp [code,u,av,List.append_assoc]
   unfold cert
   rw [hcode,← hlen,List.drop_left,← hv,List.take_length]

 theorem old_poly (p : Polynomial ℕ) : ComputableTidilyInPolyTime (fun q : Word × Word => old p q.1 q.2)
     (encPair encBits encBits) encBits := by
   have hp := ComputableTidilyInPolyTime.unary_eval p
   unfold old
   fun_prop
 theorem index_poly (p b : Polynomial ℕ) : ComputableTidilyInPolyTime (fun q : Word × Word => index p b q.1 q.2)
     (encPair encBits encBits) encUnary := by
   have hp := ComputableTidilyInPolyTime.unary_eval p
   have hb := ComputableTidilyInPolyTime.unary_eval b
   change ComputableTidilyInPolyTime (fun q : Word × Word => index p b q.1 q.2) _ _
   unfold index
   simp_rw [AuxiliaryData.leading_true_length]
   apply AuxiliaryData.first_false_poly.comp (g := fun q : Word × Word => (q.2.drop (p.eval q.1.length)).take (b.eval q.1.length))
   fun_prop
 theorem answer_poly (p b : Polynomial ℕ) : ComputableTidilyInPolyTime (fun q : Word × Word => answer p b q.1 q.2)
     (encPair encBits encBits) encBits := by
   have hp := ComputableTidilyInPolyTime.unary_eval p
   have hb := ComputableTidilyInPolyTime.unary_eval b
   have hi := index_poly p b
   unfold answer
   fun_prop
 theorem cert_poly (p b c : Polynomial ℕ) : ComputableTidilyInPolyTime (fun q : Word × Word => cert p b c q.1 q.2)
     (encPair encBits encBits) encBits := by
   have hp := ComputableTidilyInPolyTime.unary_eval p
   have hb := ComputableTidilyInPolyTime.unary_eval b
   have hc := ComputableTidilyInPolyTime.unary_eval c
   unfold cert
   fun_prop

end StudentTeacher976.Adaptivity.CertifiedReply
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
namespace StudentTeacher976.Adaptivity.ExactTotalSearchData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def encode (b : Polynomial ℕ) (x y : Word) : Word := CertifiedReply.code b x [] y []
noncomputable def decode (b : Polynomial ℕ) (x z : Word) : Word := CertifiedReply.answer 0 b x z
def encodePost (b : Polynomial ℕ) (s : Word) : Word := encode b (field s 0) (field s 1)
noncomputable def decodePost (b : Polynomial ℕ) (s : Word) : Word := decode b (field s 0) (field s 1)
noncomputable def argument (b : Polynomial ℕ) (s : Word) : Word := tup [field s 0,decodePost b s]
noncomputable def guard (b : Polynomial ℕ) (s : Word) : Bool :=
  decide (tup [field s 0,field s 1]=s) &&
    (decide ((field s 1).length=(2*b).eval (field s 0).length) &&
      decide (encodePost b (argument b s)=field s 1))
noncomputable def relation (T : SearchRelation) (b : Polynomial ℕ) (x z : Word) : Prop :=
  z.length=(2*b).eval x.length ∧ encode b x (decode b x z)=z ∧ T x (decode b x z)

theorem encode_length (b : Polynomial ℕ) (x y : Word) (hy : y.length≤b.eval x.length) :
    (encode b x y).length=(2*b).eval x.length := by
  simpa [encode,CertifiedReply.width] using
    CertifiedReply.code_length 0 b 0 x [] y [] (by simp) hy (by simp)
theorem decode_encode (b : Polynomial ℕ) (x y : Word) (hy : y.length≤b.eval x.length) :
    decode b x (encode b x y)=y := by
  exact CertifiedReply.answer_code 0 b x [] y [] (by simp) hy

theorem encodePost_poly (b : Polynomial ℕ) : ComputableTidilyInPolyTime (encodePost b) encBits encBits := by
  have hx := field_poly 0
  have hy := field_poly 1
  have hn := ComputableTidilyInPolyTime.length_bits.comp hy
  have hb := (ComputableTidilyInPolyTime.unary_eval b).comp
    (ComputableTidilyInPolyTime.length_bits.comp hx)
  have hr := ComputableTidilyInPolyTime.unary_sub.comp (hb.prod hn)
  have hones : ComputableTidilyInPolyTime (fun s : Word => List.replicate (field s 1).length true)
      encBits encBits := by
    convert (ComputableTidilyInPolyTime.encode encUnary).comp hn using 1
    funext s
    exact (encUnary_apply _).symm
  have hzeros : ComputableTidilyInPolyTime
      (fun s : Word => List.replicate (b.eval (field s 0).length-(field s 1).length) false)
      encBits encBits := by
    apply (bits_encList_polyTime encBool).2.tidy.comp
    apply ComputableTidilyInPolyTime.replicate
    · exact hr
    · exact ComputableTidilyInPolyTime.const false
  unfold encodePost encode CertifiedReply.code
  simp only [List.nil_append,List.append_nil]
  exact ComputableTidilyInPolyTime.bitsAppend
    (ComputableTidilyInPolyTime.bitsAppend hones hzeros)
    (ComputableTidilyInPolyTime.bitsAppend hy hzeros)
theorem decodePost_poly (b : Polynomial ℕ) : ComputableTidilyInPolyTime (decodePost b) encBits encBits :=
  (CertifiedReply.answer_poly 0 b).comp ((field_poly 0).prod (field_poly 1))
theorem argument_poly (b : Polynomial ℕ) : ComputableTidilyInPolyTime (argument b) encBits encBits := by
  have hx := field_poly 0
  have hd := decodePost_poly b
  unfold argument
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem guard_poly (b : Polynomial ℕ) : ComputableTidilyInPolyTime (guard b) encBits encBool := by
  have hx := field_poly 0
  have hz := field_poly 1
  have hp : ComputableTidilyInPolyTime (fun s : Word => tup [field s 0,field s 1]) encBits encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  have hw := (ComputableTidilyInPolyTime.unary_eval (2*b)).comp
    (ComputableTidilyInPolyTime.length_bits.comp hx)
  have hc := (encodePost_poly b).comp (argument_poly b)
  unfold guard
  fun_prop

theorem encodePost_encoded (b : Polynomial ℕ) (x y : Word) : encodePost b (tup [x,y])=encode b x y := by
  simp only [encodePost,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ]
theorem decodePost_encoded (b : Polynomial ℕ) (x z : Word) : decodePost b (tup [x,z])=decode b x z := by
  simp only [decodePost,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ]
theorem encode_argument (b : Polynomial ℕ) (s : Word) :
    encodePost b (argument b s)=encode b (field s 0) (decode b (field s 0) (field s 1)) := by
  simp only [argument,encodePost_encoded,decodePost]
private theorem pair_mem (T : SearchRelation) (x y : Word) :
    (∃ a z,tup [x,y]=tup [a,z] ∧ T a z) ↔ T x y := by
  constructor
  · rintro ⟨a,z,he,hT⟩
    have hd := congrArg TupleCodec.decodeTuple he
    simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
    obtain ⟨rfl,rfl⟩ := hd
    exact hT
  · exact fun hT => ⟨x,y,rfl,hT⟩

theorem graph (i : ℕ) (T : SearchRelation)
    (hT : {s | ∃ x y,s=tup [x,y] ∧ T x y}∈Delta i) (b : Polynomial ℕ) :
    {s | ∃ x z,s=tup [x,z] ∧ relation T b x z}∈Delta i := by
  have h := delta_uniform_guarded_preimage i _ hT (argument b)
    (pure_inFP i _ (argument_poly b)) (guard b) (guard_poly b)
  have heq : {s | guard b s=true ∧ argument b s∈{u | ∃ x y,u=tup [x,y] ∧ T x y}}=
      {s | ∃ x z,s=tup [x,z] ∧ relation T b x z} := by
    ext s
    constructor
    · rintro ⟨hg,hp⟩
      simp only [guard,Bool.and_eq_true_iff,decide_eq_true_eq] at hg
      change ∃ x y,argument b s=tup [x,y] ∧ T x y at hp
      have ht : T (field s 0) (decode b (field s 0) (field s 1)) :=
        (pair_mem T _ _).mp (by simpa only [argument,decodePost] using hp)
      refine ⟨field s 0,field s 1,hg.1.symm,hg.2.1,?_,ht⟩
      simpa only [encode_argument] using hg.2.2
    · rintro ⟨x,z,rfl,hz,hcanon,hTz⟩
      refine ⟨?_,?_⟩
      · simp only [guard,Bool.and_eq_true_iff,decide_eq_true_eq]
        refine ⟨by simp [field,TupleCodec.decode_tup],?_,?_⟩
        · simpa only [field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ] using hz
        · rw [encode_argument]
          simpa only [field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ] using hcanon
      · exact ⟨x,decode b x z,by simp [argument,decodePost,field,TupleCodec.decode_tup],hTz⟩
  rwa [heq] at h
end StudentTeacher976.Adaptivity.ExactTotalSearchData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceFunctionEmbedding
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open AdviceComputations (InFPAdvice)

theorem uniform (i : ℕ) (F : Word→Word) (hF : InFP i F) : InFPAdvice i F := by
  let G := fun s => F (field s 0)
  have hG : InFP i G := uniform_oracle_function_composition i _ F (pure_inFP i _ (field_poly 0)) hF
  refine ⟨G,0,fun _ => [],hG,by simp,?_⟩
  intro x
  simp only [G,field,TupleCodec.decode_tup,List.getD_cons_zero]
end StudentTeacher976.Adaptivity.AdviceFunctionEmbedding
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.ExactTotalSearchNormalization
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceComputations (InFPAdvice)
open ExactTotalSearchData

private theorem uniform_post (j : ℕ) (G P : Word→Word) (hG : InFP j G)
    (hP : ComputableTidilyInPolyTime P encBits encBits) :
    InFP j (fun x => P (tup [x,G x])) :=
  uniform_oracle_function_composition j _ P (uniform_oracle_input_retention j G hG) (pure_inFP j _ hP)
private theorem advised_post (j : ℕ) (G P : Word→Word) (hG : InFPAdvice j G)
    (hP : ComputableTidilyInPolyTime P encBits encBits) :
    InFPAdvice j (fun x => P (tup [x,G x])) :=
  advised_oracle_function_composition j _ P (advised_oracle_input_retention j G hG)
    (AdviceFunctionEmbedding.uniform j P (pure_inFP j _ hP))

theorem normalization (i : ℕ) (T : SearchRelation)
    (hT : {s | ∃ x y,s=tup [x,y] ∧ T x y}∈Delta i)
    (htotal : ∀ x,∃ y,T x y) (b : Polynomial ℕ)
    (hbound : ∀ x y,T x y → y.length≤b.eval x.length) :
    ∃ (U : SearchRelation) (E D : Word→Word),
      {s | ∃ x z,s=tup [x,z] ∧ U x z}∈Delta i ∧
      (∀ x,∃ z,U x z) ∧
      (∀ x z,U x z → z.length=(2*b).eval x.length) ∧
      InFP 0 E ∧ InFP 0 D ∧
      (∀ x y,T x y → U x (E (tup [x,y])) ∧ D (tup [x,E (tup [x,y])])=y) ∧
      (∀ x z,U x z → T x (D (tup [x,z])) ∧ E (tup [x,D (tup [x,z])])=z) ∧
      (∀ j : ℕ,
        (∃ F : Word→Word,InFP j F ∧ ∀ x,U x (F x)) ↔
        (∃ G : Word→Word,InFP j G ∧ ∀ x,T x (G x))) ∧
      ∀ j : ℕ,
        (∃ F : Word→Word,InFPAdvice j F ∧ ∀ x,U x (F x)) ↔
        (∃ G : Word→Word,InFPAdvice j G ∧ ∀ x,T x (G x)) := by
  let U := relation T b
  let E := encodePost b
  let D := decodePost b
  have hEs (x y : Word) : E (tup [x,y])=encode b x y := encodePost_encoded b x y
  have hDs (x z : Word) : D (tup [x,z])=decode b x z := decodePost_encoded b x z
  have hEncode (x y : Word) (hTy : T x y) :
      U x (E (tup [x,y])) ∧ D (tup [x,E (tup [x,y])])=y := by
    have hy := hbound x y hTy
    constructor
    · change relation T b x (E (tup [x,y]))
      rw [hEs]
      refine ⟨encode_length b x y hy,?_,?_⟩
      · rw [decode_encode b x y hy]
      · rw [decode_encode b x y hy]
        exact hTy
    · rw [hDs,hEs,decode_encode b x y hy]
  have hDecode (x z : Word) (hUz : U x z) :
      T x (D (tup [x,z])) ∧ E (tup [x,D (tup [x,z])])=z := by
    change z.length=(2*b).eval x.length ∧ encode b x (decode b x z)=z ∧ T x (decode b x z) at hUz
    constructor
    · rw [hDs]
      exact hUz.2.2
    · rw [hEs,hDs]
      exact hUz.2.1
  have hUt (x : Word) : ∃ z,U x z := by
    obtain ⟨y,hy⟩ := htotal x
    exact ⟨E (tup [x,y]),(hEncode x y hy).1⟩
  have hUp (x z : Word) (hUz : U x z) : z.length=(2*b).eval x.length := hUz.1
  refine ⟨U,E,D,graph i T hT b,hUt,hUp,pure_inFP 0 _ (encodePost_poly b),
    pure_inFP 0 _ (decodePost_poly b),hEncode,hDecode,?_,?_⟩
  · intro j
    constructor
    · rintro ⟨G,hG,hGs⟩
      exact ⟨fun x => D (tup [x,G x]),uniform_post j G D hG (decodePost_poly b),
        fun x => (hDecode x (G x) (hGs x)).1⟩
    · rintro ⟨G,hG,hGs⟩
      exact ⟨fun x => E (tup [x,G x]),uniform_post j G E hG (encodePost_poly b),
        fun x => (hEncode x (G x) (hGs x)).1⟩
  · intro j
    constructor
    · rintro ⟨G,hG,hGs⟩
      exact ⟨fun x => D (tup [x,G x]),advised_post j G D hG (decodePost_poly b),
        fun x => (hDecode x (G x) (hGs x)).1⟩
    · rintro ⟨G,hG,hGs⟩
      exact ⟨fun x => E (tup [x,G x]),advised_post j G E hG (encodePost_poly b),
        fun x => (hEncode x (G x) (hGs x)).1⟩
end StudentTeacher976.Adaptivity.ExactTotalSearchNormalization
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (T : SearchRelation)
    (hT : {s | ∃ x y,s=tup [x,y] ∧ T x y}∈Delta i)
    (htotal : ∀ x,∃ y,T x y) (b : Polynomial ℕ)
    (hbound : ∀ x y,T x y → y.length≤b.eval x.length) :
    ∃ (U : SearchRelation) (E D : Word→Word),
      {s | ∃ x z,s=tup [x,z] ∧ U x z}∈Delta i ∧
      (∀ x,∃ z,U x z) ∧
      (∀ x z,U x z → z.length=(2*b).eval x.length) ∧
      InFP 0 E ∧ InFP 0 D ∧
      (∀ x y,T x y → U x (E (tup [x,y])) ∧ D (tup [x,E (tup [x,y])])=y) ∧
      (∀ x z,U x z → T x (D (tup [x,z])) ∧ E (tup [x,D (tup [x,z])])=z) ∧
      (∀ j : ℕ,
        (∃ F : Word→Word,InFP j F ∧ ∀ x,U x (F x)) ↔
        (∃ G : Word→Word,InFP j G ∧ ∀ x,T x (G x))) ∧
      ∀ j : ℕ,
        (∃ F : Word→Word,InFPAdvice j F ∧ ∀ x,U x (F x)) ↔
        (∃ G : Word→Word,InFPAdvice j G ∧ ∀ x,T x (G x)) := ExactTotalSearchNormalization.normalization i T hT htotal b hbound
end
