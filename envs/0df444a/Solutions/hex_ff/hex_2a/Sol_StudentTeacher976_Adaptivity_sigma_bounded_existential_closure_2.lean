-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.sigma_bounded_existential_closure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:58:19.711052+00:00
-- url     : https://prove2.me/submissions/1779cb64-b2a3-49fc-b90d-cb1ac0e03c07

import Theorems.hex_11.hex_c0.Thm_StudentTeacher976_Adaptivity_merge_initial_alternation_block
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

end StudentTeacher976.Adaptivity.AdviceEncoding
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
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle
namespace OracleAnswerTrace
 def sourcePredicate (V : OTM) (clock : Polynomial ℕ) (q : Word) (ys : List Word) : Prop :=
   V.result (fun _ => false) (tup (q::ys)) (clock.eval (tup (q::ys)).length)=some true
end OracleAnswerTrace
end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SigmaBoundedExists
open QAdvFew.PoQOracle Turing.MultiTapeTM OracleAnswerTrace
open AdviceTeacherData (field field_poly)
noncomputable section

def pairSize (b : Polynomial ℕ) : Polynomial ℕ := 2*Polynomial.X+2*b+4

def polynomials (b p0 : Polynomial ℕ) (ps : List (Polynomial ℕ)) : List (Polynomial ℕ) :=
  (b+p0.comp (pairSize b))::ps.map (fun p => p.comp (pairSize b))

def matrix (b : Polynomial ℕ) (V : OTM) (clock : Polynomial ℕ) (x : Word) (ys : List Word) : Prop :=
  sourcePredicate V clock (tup [x,(ys.headD []).take (b.eval x.length)])
    ((ys.headD []).drop (b.eval x.length)::ys.tail)

def argument (b : Polynomial ℕ) (s : Word) : Word :=
  let x := field s 0
  let w := field s 1
  tup (tup [x,w.take (b.eval x.length)]::w.drop (b.eval x.length)::(TupleCodec.decodeTuple s).drop 2)

theorem argument_poly (b : Polynomial ℕ) :
    ComputableTidilyInPolyTime (argument b) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hb := ComputableTidilyInPolyTime.unary_eval b
  have hd := TupleCodec.decoder_poly.tidy
  have hp : ComputableTidilyInPolyTime
      (fun s : Word => tup [field s 0,(field s 1).take (b.eval (field s 0).length)]) encBits encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  unfold argument
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem argument_encoded (b : Polynomial ℕ) (x : Word) (ys : List Word) :
    argument b (tup (x::ys))=
      tup (tup [x,(ys.headD []).take (b.eval x.length)]::(ys.headD []).drop (b.eval x.length)::ys.tail) := by
  cases ys <;> simp [argument,field,TupleCodec.decode_tup]

theorem pair_length (b : Polynomial ℕ) (x y : Word) (hy : y.length=b.eval x.length) :
    (tup [x,y]).length=(pairSize b).eval x.length := by
  rw [AdviceEncoding.tup_pair_length,hy]
  simp [pairSize]

theorem exists_iff_normal_form (L : Language) (V : OTM) (clock p0 : Polynomial ℕ)
    (ps : List (Polynomial ℕ))
    (hrep : ∀ s : Word,s∈L ↔ AvgPHETH.AltLen ((p0::ps).map (fun p => p.eval s.length)) true
      (sourcePredicate V clock s))
    (b : Polynomial ℕ) (x : Word) :
    (∃ y : Word,y.length=b.eval x.length ∧ tup [x,y]∈L) ↔
      AvgPHETH.AltLen ((polynomials b p0 ps).map (fun p => p.eval x.length)) true
        (matrix b V clock x) := by
  let A := b.eval x.length
  let D := (pairSize b).eval x.length
  let B := p0.eval D
  let bs := ps.map (fun p => p.eval D)
  have hp : (polynomials b p0 ps).map (fun p => p.eval x.length)=(A+B)::bs := by
    simp [polynomials,A,B,bs,D,List.map_map,Polynomial.eval_comp]
  rw [hp]
  have hfirst : (∃ y : Word,y.length=b.eval x.length ∧ tup [x,y]∈L) ↔
      ∃ y : Word,y.length=A ∧ AvgPHETH.AltLen (B::bs) true
        (fun ys => sourcePredicate V clock (tup [x,y]) ys) := by
    apply exists_congr
    intro y
    apply and_congr_right
    intro hy
    have hylen := pair_length b x y hy
    simpa only [hylen,List.map_cons,B,bs,D] using hrep (tup [x,y])
  have hmerge := merge_initial_alternation_block true A B bs
    (fun y ys => sourcePredicate V clock (tup [x,y]) ys)
  have hmatrix : (fun ys : List Word =>
      sourcePredicate V clock (tup [x,(ys.headD []).take A])
        ((ys.headD []).drop A::ys.tail))=matrix b V clock x := by
    funext ys
    rfl
  rw [hmatrix] at hmerge
  exact hfirst.trans (by simpa only [Bool.true_eq,↓reduceIte] using hmerge)

end
end StudentTeacher976.Adaptivity.SigmaBoundedExists
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle Turing.MultiTapeTM
open OracleAnswerTrace SigmaBoundedExists

theorem sigma_succ_bounded_exists (i : ℕ) (L : Language) (hL : L∈Sigma (i+1)) (b : Polynomial ℕ) :
    {x : Word | ∃ y : Word,y.length=b.eval x.length ∧ tup [x,y]∈L}∈Sigma (i+1) := by
  obtain ⟨V,clock,ps,hps,hVtotal,hrep⟩ := hL
  cases ps with
  | nil => simp at hps
  | cons p0 ps =>
    let F := fun s : Word => (V.result (fun _ => false) s (clock.eval s.length)).getD false
    have hF : ComputableTidilyInPolyTime F encBits encBool := native_boolean_pure V clock
    let cpu := fun s : Word => F (SigmaBoundedExists.argument b s)
    have hcpu : ComputableTidilyInPolyTime cpu encBits encBool := hF.comp (argument_poly b)
    have hword : ComputableTidilyInPolyTime (fun s : Word => [cpu s]) encBits encBits :=
      hcpu.bitsCons (ComputableTidilyInPolyTime.const [])
    obtain ⟨N,t,hN⟩ := pure_word_machine _ hword (fun _ => false)
    refine ⟨N,t,polynomials b p0 ps,?_,?_,?_⟩
    · simpa only [polynomials,List.length_cons,List.length_map] using hps
    · intro s
      rw [(hN s).1]
      rfl
    · intro x
      change (∃ y : Word,y.length=b.eval x.length ∧ tup [x,y]∈L) ↔
        AvgPHETH.AltLen ((polynomials b p0 ps).map (fun p => p.eval x.length)) true
          (fun ys => N.result (fun _ => false) (tup (x::ys)) (t.eval (tup (x::ys)).length)=some true)
      have he : (fun ys : List Word =>
          N.result (fun _ => false) (tup (x::ys)) (t.eval (tup (x::ys)).length)=some true)=
            SigmaBoundedExists.matrix b V clock x := by
        funext ys
        apply propext
        rw [(hN (tup (x::ys))).1]
        simp only [List.headD_cons,Option.some.injEq]
        change F (SigmaBoundedExists.argument b (tup (x::ys)))=true ↔ _
        rw [argument_encoded]
        exact getD_true_iff _
      rw [he]
      exact exists_iff_normal_form L V clock p0 ps hrep b x

end StudentTeacher976.Adaptivity
end

section
open StudentTeacher976.Adaptivity QAdvFew.PoQOracle
theorem solution (i : ℕ) (L : StudentTeacher976.Adaptivity.Language)
    (hL : L∈StudentTeacher976.Adaptivity.Sigma (i+1)) (b : Polynomial ℕ) :
    {x : Word | ∃ y : Word,y.length=b.eval x.length ∧ tup [x,y]∈L}∈
      StudentTeacher976.Adaptivity.Sigma (i+1) :=
  sigma_succ_bounded_exists i L hL b
end
