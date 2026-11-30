-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.sigma_oracle_tagged_join
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:43:03.796054+00:00
-- url     : https://prove2.me/submissions/a3de11dc-19a2-47bc-83e1-07ada9445d42

import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_fe.hex_66.Thm_StudentTeacher976_Adaptivity_base_oracle_elimination
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_e4.hex_b7.Thm_StudentTeacher976_Adaptivity_clocked_oracle_pure_simulation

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
open QAdvFew.PoQOracle Turing.MultiTapeTM
 theorem getD_true_iff (o : Option Bool) : o.getD false = true ↔ o = some true := by
   cases o with
   | none => simp
   | some b => cases b <;> simp


 theorem sigma_zero_oracle_pure (O : Oracle) (hO : {x | O x = true} ∈ Sigma 0) :
     ComputableTidilyInPolyTime O encBits encBool :=
   base_oracle_elimination.1 O hO

 theorem inFP_zero_pure {f : Word → Word} (h : InFP 0 f) :
     ComputableTidilyInPolyTime f encBits encBits :=
   base_oracle_elimination.2 f h

 theorem length_function_pure (r : ℕ → ℕ) (hr : PolyTimeLength r) :
     ComputableTidilyInPolyTime (fun x : Word => r x.length) encBits encUnary := by
   have h := ComputableTidilyInPolyTime.length_bits.comp (inFP_zero_pure hr)
   simpa only [Function.comp_def, List.length_replicate] using h

 theorem resource_function_pure (r : ℕ → ℕ) (hr : PolyTimeLength r) :
     ComputableTidilyInPolyTime (fun x : Word => resource r x.length) encBits encUnary := by
   have hpad : ComputableTidilyInPolyTime (fun x : Word => if x.isEmpty then [false] else x) encBits encBits :=
     ComputableTidilyInPolyTime.bitsIsEmpty.cond (ComputableTidilyInPolyTime.const [false]) ComputableTidilyInPolyTime.id'
   have h := (length_function_pure r hr).comp hpad
   convert h using 1
   funext x
   cases x with
   | nil => simp [resource]
   | cons b x => simp [resource, Nat.max_eq_right (show 1 ≤ x.length+1 by omega)]

end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle Turing.MultiTapeTM
 theorem native_boolean_pure (M : OTM) (p : Polynomial ℕ) :
     ComputableTidilyInPolyTime (fun x : Word => (M.result (fun _ => false) x (p.eval x.length)).getD false) encBits encBool :=
   (clocked_oracle_pure_simulation (fun _ => false) (ComputableTidilyInPolyTime.const false) M p).1
end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NativeBatch
 theorem polyEvalMono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
   simp only [Polynomial.eval_eq_sum, Polynomial.sum]
   apply Finset.sum_le_sum
   intro i hi
   exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

end StudentTeacher976.Adaptivity.NativeBatch
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SigmaClosure
open QAdvFew.PoQOracle Turing.MultiTapeTM
theorem extend_word (n m : ℕ) (hnm : n ≤ m) (u : Word) (hu : u.length = n) :
    ∃ w : Word, w.length = m ∧ w.take n = u := by
  refine ⟨u ++ List.replicate (m - n) false, ?_, ?_⟩
  · simp [hu]; omega
  · rw [← hu, List.take_left]

 theorem altLen_trim {short long : List ℕ} (hrel : List.Forall₂ (· ≤ ·) short long)
    (start : Bool) (P : List Word → Prop) :
    AvgPHETH.AltLen long start
        (fun ys => P (List.zipWith (fun n w => w.take n) short ys)) ↔
      AvgPHETH.AltLen short start P := by
  induction hrel generalizing start P with
  | nil => rfl
  | @cons n m ns ms hnm htail ih =>
    cases start with
    | true =>
      change (∃ w : Word, w.length = m ∧ AvgPHETH.AltLen ms false
        (fun ys => P (w.take n :: List.zipWith (fun n w => w.take n) ns ys))) ↔
        ∃ u : Word, u.length = n ∧ AvgPHETH.AltLen ns false (fun ys => P (u :: ys))
      constructor
      · rintro ⟨w, hw, hrec⟩
        refine ⟨w.take n, by simp [hw, Nat.min_eq_left hnm], ?_⟩
        exact (ih false (fun ys => P (w.take n :: ys))).mp hrec
      · rintro ⟨u, hu, hrec⟩
        obtain ⟨w, hw, ht⟩ := extend_word n m hnm u hu
        refine ⟨w, hw, ?_⟩
        rw [ht]
        exact (ih false (fun ys => P (u :: ys))).mpr hrec
    | false =>
      change (∀ w : Word, w.length = m → AvgPHETH.AltLen ms true
        (fun ys => P (w.take n :: List.zipWith (fun n w => w.take n) ns ys))) ↔
        ∀ u : Word, u.length = n → AvgPHETH.AltLen ns true (fun ys => P (u :: ys))
      constructor
      · intro h u hu
        obtain ⟨w, hw, ht⟩ := extend_word n m hnm u hu
        have hrec := h w hw
        rw [ht] at hrec
        exact (ih true (fun ys => P (u :: ys))).mp hrec
      · intro h w hw
        have hrec := h (w.take n) (by simp [hw, Nat.min_eq_left hnm])
        exact (ih true (fun ys => P (w.take n :: ys))).mpr hrec


 def outer (w : Word) : Word := (TupleCodec.decodeTuple w).headD []
 def rest (w : Word) : List Word := (TupleCodec.decodeTuple w).tail
 def inner (w : Word) : Word := (outer w).tail
 def trimmed (ps : List (Polynomial ℕ)) (w : Word) : List Word :=
   List.zipWith (fun n s => s.take n) (ps.map fun p => p.eval (inner w).length) (rest w)
 def argument (ps : List (Polynomial ℕ)) (w : Word) : Word := tup (inner w :: trimmed ps w)

 theorem outer_poly : ComputableTidilyInPolyTime outer encBits encBits :=
   (ComputableTidilyInPolyTime.headD []).comp TupleCodec.decoder_poly.tidy
 theorem rest_poly : ComputableTidilyInPolyTime rest encBits (encList encBits) :=
   (ComputableTidilyInPolyTime.tail (encA := encBits)).comp TupleCodec.decoder_poly.tidy
 theorem inner_poly : ComputableTidilyInPolyTime inner encBits encBits := by
   exact (ComputableTidilyInPolyTime.tail (encA := encBool)).comp outer_poly
 theorem bounds_poly (ps : List (Polynomial ℕ)) :
     ComputableTidilyInPolyTime (fun w => ps.map fun p => p.eval (inner w).length) encBits (encList encUnary) := by
   apply ComputableTidilyInPolyTime.mapConst
   intro p hp
   exact (ComputableTidilyInPolyTime.unary_eval p).comp (ComputableTidilyInPolyTime.length_bits.comp inner_poly)
 theorem trimmed_poly (ps : List (Polynomial ℕ)) :
     ComputableTidilyInPolyTime (trimmed ps) encBits (encList encBits) := by
   have hz := (ComputableTidilyInPolyTime.zip encUnary encBits).comp ((bounds_poly ps).prod rest_poly)
   have ht : ComputableTidilyInPolyTime (fun p : ℕ × Word => p.2.take p.1)
       (encPair encUnary encBits) encBits := by fun_prop
   have hh := (ComputableTidilyInPolyTime.map ht).comp hz
   change ComputableTidilyInPolyTime (fun w => List.zipWith (fun n s => s.take n)
     (ps.map fun p => p.eval (inner w).length) (rest w)) encBits (encList encBits)
   simp only [Function.comp_def,List.map_zip_eq_zipWith] at hh
   have he : Function.curry (fun p : ℕ × Word => p.2.take p.1) = (fun n s => s.take n) := rfl
   rw [he] at hh
   exact hh
 theorem argument_poly (ps : List (Polynomial ℕ)) : ComputableTidilyInPolyTime (argument ps) encBits encBits :=
   TupleCodec.encode_poly.comp (inner_poly.cons' (trimmed_poly ps))

 def decision (V0 V1 : OTM) (p0 p1 : Polynomial ℕ) (ps0 ps1 : List (Polynomial ℕ)) (s : Word) : Word :=
   [if (outer s).headD false then (V1.result (fun _ => false) (argument ps1 s) (p1.eval (argument ps1 s).length)).getD false
     else (V0.result (fun _ => false) (argument ps0 s) (p0.eval (argument ps0 s).length)).getD false]
 theorem decision_poly (V0 V1 : OTM) (p0 p1 : Polynomial ℕ) (ps0 ps1 : List (Polynomial ℕ)) :
     ComputableTidilyInPolyTime (decision V0 V1 p0 p1 ps0 ps1) encBits encBits := by
   have h0 := (native_boolean_pure V0 p0).comp (argument_poly ps0)
   have h1 := (native_boolean_pure V1 p1).comp (argument_poly ps1)
   unfold decision
   apply ComputableTidilyInPolyTime.bitsCons
   · apply ComputableTidilyInPolyTime.cond
     · exact (ComputableTidilyInPolyTime.headD false).comp outer_poly
     · exact h1
     · exact h0
   · exact ComputableTidilyInPolyTime.const []

 noncomputable def common (ps qs : List (Polynomial ℕ)) : List (Polynomial ℕ) := List.zipWith (·+·) ps qs
 theorem first_lengths (ps qs : List (Polynomial ℕ)) (hlen : ps.length = qs.length) (a b : ℕ) (hab : a ≤ b) :
     List.Forall₂ (· ≤ ·) (ps.map fun p => p.eval a) ((common ps qs).map fun p => p.eval b) := by
   induction ps generalizing qs with
   | nil => simp [common]
   | cons p ps ih =>
     cases qs with
     | nil => simp at hlen
     | cons q qs =>
       apply List.Forall₂.cons
       · have hm := NativeBatch.polyEvalMono p hab
         simp only [common,List.zipWith_cons_cons,List.map_cons,Polynomial.eval_add]
         omega
       · exact ih qs (by simpa using hlen)
 theorem second_lengths (ps qs : List (Polynomial ℕ)) (hlen : ps.length = qs.length) (a b : ℕ) (hab : a ≤ b) :
     List.Forall₂ (· ≤ ·) (qs.map fun p => p.eval a) ((common ps qs).map fun p => p.eval b) := by
   induction ps generalizing qs with
   | nil => have hq : qs=[] := List.length_eq_zero_iff.mp (by simpa using hlen.symm); subst qs; simp [common]
   | cons p ps ih =>
     cases qs with
     | nil => simp at hlen
     | cons q qs =>
       apply List.Forall₂.cons
       · have hm := NativeBatch.polyEvalMono q hab
         simp only [common,List.zipWith_cons_cons,List.map_cons,Polynomial.eval_add]
         omega
       · exact ih qs (by simpa using hlen)

 def taggedJoin (L0 L1 : Language) : Language := {w | if w.headD false then w.tail ∈ L1 else w.tail ∈ L0}

 theorem taggedJoin_sigma (i : ℕ) (L0 L1 : Language) (h0 : L0 ∈ Sigma i) (h1 : L1 ∈ Sigma i) :
     taggedJoin L0 L1 ∈ Sigma i := by
   obtain ⟨V0,p0,ps0,hlen0,ht0,hL0⟩ := h0
   obtain ⟨V1,p1,ps1,hlen1,ht1,hL1⟩ := h1
   obtain ⟨M,p,hM⟩ := pure_word_machine (decision V0 V1 p0 p1 ps0 ps1) (decision_poly ..) (fun _ => false)
   have hlen : ps0.length=ps1.length := hlen0.trans hlen1.symm
   refine ⟨M,p,common ps0 ps1,?_,?_,?_⟩
   · simp [common,hlen0,hlen1]
   · intro s; rw [(hM s).1]; rfl
   · intro w
     have htail : w.tail.length ≤ w.length := by simp only [List.length_tail]; omega
     have hfirst := first_lengths ps0 ps1 hlen w.tail.length w.length htail
     have hsecond := second_lengths ps0 ps1 hlen w.tail.length w.length htail
     change (if w.headD false then w.tail ∈ L1 else w.tail ∈ L0) ↔ _
     simp only [(hM _).1,decision,List.headD_cons,Option.some.injEq]
     by_cases hb : w.headD false = true
     · simp only [hb,Bool.false_eq_true,↓reduceIte]
       rw [hL1]
       have ht := altLen_trim hsecond true (fun ys => V1.result (fun _ => false) (tup (w.tail::ys))
         (p1.eval (tup (w.tail::ys)).length) = some true)
       simpa only [outer,inner,rest,argument,trimmed,TupleCodec.decode_tup,List.headD_cons,List.tail_cons,hb,
         Bool.false_eq_true,↓reduceIte,getD_true_iff] using ht.symm
     · simp only [hb,Bool.false_eq_true,↓reduceIte]
       rw [hL0]
       have ht := altLen_trim hfirst true (fun ys => V0.result (fun _ => false) (tup (w.tail::ys))
         (p0.eval (tup (w.tail::ys)).length) = some true)
       simpa only [outer,inner,rest,argument,trimmed,TupleCodec.decode_tup,List.headD_cons,List.tail_cons,hb,
         Bool.false_eq_true,↓reduceIte,getD_true_iff] using ht.symm

end StudentTeacher976.Adaptivity.SigmaClosure
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (L0 L1 : StudentTeacher976.Adaptivity.Language)
    (h0 : L0∈StudentTeacher976.Adaptivity.Sigma i)
    (h1 : L1∈StudentTeacher976.Adaptivity.Sigma i) :
    {w : Word | if w.headD false then w.tail∈L1 else w.tail∈L0}∈
      StudentTeacher976.Adaptivity.Sigma i :=
  SigmaClosure.taggedJoin_sigma i L0 L1 h0 h1
end
