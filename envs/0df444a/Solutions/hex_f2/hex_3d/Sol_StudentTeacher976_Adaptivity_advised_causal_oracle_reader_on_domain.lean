-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.advised_causal_oracle_reader_on_domain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:23:46.56871+00:00
-- url     : https://prove2.me/submissions/d34d3d01-e86a-48e5-b10a-aac2b39732a7

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_9d.hex_57.Thm_StudentTeacher976_Adaptivity_advised_oracle_function_composition
import Theorems.hex_1f.hex_23.Thm_StudentTeacher976_Adaptivity_advised_oracle_input_retention
import Theorems.hex_44.hex_45.Thm_StudentTeacher976_Adaptivity_advised_bounded_iteration_on_domain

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
namespace StudentTeacher976.Adaptivity.AdvisedCausalReaderDomain
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open AdviceComputations (InFPAdvice)

theorem uniform_advice (i : ℕ) (F : Word → Word) (hF : InFP i F) : InFPAdvice i F := by
  refine ⟨fun s => F (field s 0),0,fun _ => [],
    uniform_oracle_function_composition i _ F (pure_inFP i _ (field_poly 0)) hF,by simp,?_⟩
  intro x
  simp [field,TupleCodec.decode_tup]
theorem pure_advice (i : ℕ) (F : Word → Word) (hF : ComputableTidilyInPolyTime F encBits encBits) :
    InFPAdvice i F := uniform_advice i F (pure_inFP i F hF)

def interface (x : Word) (t : ℕ) (a : Word) : Word := tup [x,List.replicate t true,a]
def prepareArgument (s : Word) : Word := interface (field s 0) (field s 1).length (field s 1)
def replyArgument (Q : Word → Word) (s : Word) : Word :=
  tup [field s 0,List.replicate (field s 1).length true,field s 1,Q (prepareArgument s)]
def post (C : Word → Bool) (u : Word) : Word :=
  let s := field u 0
  tup [field s 0,field s 1++[if C (prepareArgument s) then (field u 1).headD false else false]]
def step (Q : Word → Word) (C : Word → Bool) (F : Word → Word) (s : Word) : Word :=
  post C (tup [s,F (replyArgument Q s)])
def prep (p : Polynomial ℕ) (x : Word) : ℕ × Word := (p.eval x.length,tup [x,[]])

theorem prepareArgument_poly : ComputableTidilyInPolyTime prepareArgument encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  unfold prepareArgument interface
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem replyArgument_poly (Q : Word → Word) (hQ : ComputableTidilyInPolyTime Q encBits encBits) :
    ComputableTidilyInPolyTime (replyArgument Q) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hquery : ComputableTidilyInPolyTime (fun s => Q (prepareArgument s)) encBits encBits :=
    hQ.comp prepareArgument_poly
  have hu : ComputableTidilyInPolyTime (fun s : Word => List.replicate (field s 1).length true)
      encBits encBits := by
    simpa only [encUnary_apply,Function.comp_def] using (ComputableTidilyInPolyTime.length_bits.comp h1).encoded
  exact TupleCodec.encode_poly.comp (h0.cons' (hu.cons' (h1.cons'
    (hquery.cons' (ComputableTidilyInPolyTime.const [])))))
theorem post_poly (C : Word → Bool) (hC : ComputableTidilyInPolyTime C encBits encBool) :
    ComputableTidilyInPolyTime (post C) encBits encBits := by
  have hc : ComputableTidilyInPolyTime (fun u => C (prepareArgument (field u 0))) encBits encBool :=
    hC.comp (prepareArgument_poly.comp (field_poly 0))
  have hx := (field_poly 0).comp (field_poly 0)
  have ha := (field_poly 1).comp (field_poly 0)
  have h1 := field_poly 1
  have hb : ComputableTidilyInPolyTime (fun u : Word => if C (prepareArgument (field u 0)) then
      (field u 1).headD false else false) encBits encBool :=
    hc.cond ((ComputableTidilyInPolyTime.headD (encA := encBool) (encL := encBits) false).comp h1)
      (ComputableTidilyInPolyTime.const false)
  exact TupleCodec.encode_poly.comp (hx.cons' ((ha.bitsAppend
    (hb.bitsCons (ComputableTidilyInPolyTime.const []))).cons' (ComputableTidilyInPolyTime.const [])))
theorem prep_poly (p : Polynomial ℕ) : ComputableTidilyInPolyTime (prep p)
    encBits (encPair encUnary encBits) := by
  have hn := (ComputableTidilyInPolyTime.unary_eval p).comp ComputableTidilyInPolyTime.length_bits
  have hs : ComputableTidilyInPolyTime (fun x : Word => tup [x,[]]) encBits encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  exact hn.prod hs

theorem step_advice (i : ℕ) (Q : Word → Word) (C : Word → Bool)
    (hQ : ComputableTidilyInPolyTime Q encBits encBits)
    (hC : ComputableTidilyInPolyTime C encBits encBool)
    (F : Word → Word) (hF : InFPAdvice i F) : InFPAdvice i (step Q C F) :=
  advised_oracle_function_composition i (fun s => tup [s,F (replyArgument Q s)]) (post C)
    (advised_oracle_input_retention i _ (advised_oracle_function_composition i _ F
      (pure_advice i _ (replyArgument_poly Q hQ)) hF)) (pure_advice i _ (post_poly C hC))

def run (Q : Word → Word) (C : Word → Bool) (F : Word → Word) (x : Word) : ℕ → Word
  | 0 => []
  | t+1 => run Q C F x t++[if C (interface x t (run Q C F x t)) then
      (F (tup [x,List.replicate t true,run Q C F x t,Q (interface x t (run Q C F x t))])).headD false else false]
theorem run_length (Q : Word → Word) (C : Word → Bool) (F : Word → Word) (x : Word) (n : ℕ) :
    (run Q C F x n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run,ih]
theorem step_encoded (Q : Word → Word) (C : Word → Bool) (F : Word → Word) (x a : Word) :
    step Q C F (tup [x,a])=tup [x,a++[if C (interface x a.length a) then
      (F (tup [x,List.replicate a.length true,a,Q (interface x a.length a)])).headD false else false]] := by
  simp [step,post,replyArgument,prepareArgument,field,TupleCodec.decode_tup]
theorem iterate_encoded (Q : Word → Word) (C : Word → Bool) (F : Word → Word) (x : Word) (n : ℕ) :
    (step Q C F)^[n] (tup [x,[]])=tup [x,run Q C F x n] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,step_encoded,run_length,run]
theorem pair_length (x a : Word) : (tup [x,a]).length=2*x.length+2*a.length+4 := by
  have hf (w : Word) : (w.flatMap (fun b => [true,b])).length=2*w.length := by simp [Nat.mul_comm]
  change (x.flatMap (fun b => [true,b])++[false,false]++
    (a.flatMap (fun b => [true,b])++[false,false]++[])).length=_
  simp only [List.length_append,List.length_cons,List.length_nil,hf]
  omega

theorem recover (i : ℕ) (O : Oracle) (Q : Word → Word) (C : Word → Bool)
    (hQ : ComputableTidilyInPolyTime Q encBits encBits)
    (hC : ComputableTidilyInPolyTime C encBits encBool)
    (F : Word → Word) (hF : InFPAdvice i F) (p : Polynomial ℕ) (A : Set Word)
    (a : Word → ℕ → Word) (hinit : ∀ x,a x 0=[])
    (hnext : ∀ x t,a x (t+1)=a x t++[if C (tup [x,List.replicate t true,a x t]) then
      O (Q (tup [x,List.replicate t true,a x t])) else false])
    (hcorrect : ∀ x∈A,∀ t<p.eval x.length,C (tup [x,List.replicate t true,a x t])=true →
      (F (tup [x,List.replicate t true,a x t,Q (tup [x,List.replicate t true,a x t])])).headD false=
        O (Q (tup [x,List.replicate t true,a x t]))) :
    ∃ R : Word → Word,InFPAdvice i R ∧ ∀ x∈A,R x=tup [x,a x (p.eval x.length)] := by
  obtain ⟨R,hR,hRs⟩ := advised_bounded_iteration_on_domain i (step Q C F) (step_advice i Q C hQ hC F hF)
    (prep p) (prep_poly p) (2*Polynomial.X+2*p+4) Set.univ (by
      intro x hx j hj
      change ((step Q C F)^[j] (tup [x,[]])).length≤_
      rw [iterate_encoded,pair_length,run_length]
      change j≤p.eval x.length at hj
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
      omega)
  refine ⟨R,hR,?_⟩
  intro x hx
  have he : ∀ n≤p.eval x.length,run Q C F x n=a x n := by
    intro n hn
    induction n with
    | zero => exact (hinit x).symm
    | succ n ih =>
      rw [run,ih (by omega),hnext]
      simp only [interface]
      by_cases hc : C (tup [x,List.replicate n true,a x n])=true
      · simp only [hc,if_true]
        rw [hcorrect x hx n (by omega) hc]
      · have hcf : C (tup [x,List.replicate n true,a x n])=false := Bool.eq_false_iff.mpr hc
        simp only [hcf,Bool.false_eq_true,if_false]
  rw [hRs x (Set.mem_univ x)]
  change (step Q C F)^[p.eval x.length] (tup [x,[]])=tup [x,a x (p.eval x.length)]
  rw [iterate_encoded,he _ le_rfl]

end StudentTeacher976.Adaptivity.AdvisedCausalReaderDomain
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (O : Oracle) (Q : Word → Word) (C : Word → Bool)
    (hQ : ComputableTidilyInPolyTime Q encBits encBits)
    (hC : ComputableTidilyInPolyTime C encBits encBool)
    (F : Word → Word) (hF : InFPAdvice i F) (p : Polynomial ℕ) (A : Set Word)
    (a : Word → ℕ → Word) (hinit : ∀ x,a x 0=[])
    (hnext : ∀ x t,a x (t+1)=a x t++[if C (tup [x,List.replicate t true,a x t]) then
      O (Q (tup [x,List.replicate t true,a x t])) else false])
    (hcorrect : ∀ x∈A,∀ t<p.eval x.length,C (tup [x,List.replicate t true,a x t])=true →
      (F (tup [x,List.replicate t true,a x t,Q (tup [x,List.replicate t true,a x t])])).headD false=
        O (Q (tup [x,List.replicate t true,a x t]))) :
    ∃ R : Word → Word,InFPAdvice i R ∧ ∀ x∈A,R x=tup [x,a x (p.eval x.length)] := AdvisedCausalReaderDomain.recover i O Q C hQ hC F hF p A a hinit hnext hcorrect
end
