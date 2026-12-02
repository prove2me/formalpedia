-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.advised_winning_presentations_of_hard_relations_have_linear_refutation_width
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T16:04:03.171266+00:00
-- url     : https://prove2.me/submissions/d972eaa6-38cd-4817-9a5e-31dfc214fab2

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_34.hex_6d.Thm_StudentTeacher976_Adaptivity_constant_width_refuter
import Theorems.hex_8c.hex_38.Thm_StudentTeacher976_Adaptivity_uniform_oracle_batch_map
import Theorems.hex_12.hex_ce.Thm_StudentTeacher976_Adaptivity_advice_honest_teacher_selector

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
namespace StudentTeacher976.Adaptivity.HardGameRefutationWidth
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open AdviceComputations (InFPAdvice)

def calls (s : Word) : Word := tup
  ((TupleCodec.decodeTuple (field s 1)).map fun y => tup [field s 0,y])
theorem calls_poly : ComputableTidilyInPolyTime calls encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hd := TupleCodec.decoder_poly.tidy.comp h1
  unfold calls
  apply TupleCodec.encode_poly.comp
  apply ComputableTidilyInPolyTime.mapWithInput hd
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem polynomial_dominates (c : Polynomial ℕ) (hnonconstant : ¬∃ b : ℕ,c=Polynomial.C b) :
    ∀ n,n≤c.eval n := by
  have hex : ∃ j : ℕ,0<j ∧ c.coeff j≠0 := by
    by_contra! h
    apply hnonconstant
    refine ⟨c.coeff 0,?_⟩
    ext j
    cases j with
    | zero => simp
    | succ j => simp [h (j+1) (by omega)]
  obtain ⟨j,hj,hcoef⟩ := hex
  intro n
  have hpow : n≤n^j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    by_cases hn : n=0
    · simp [hn]
    · have hp : 1≤n^k := pow_pos (Nat.pos_of_ne_zero hn) k
      simpa only [pow_succ,one_mul] using Nat.mul_le_mul_right n hp
  have hc : 1≤c.coeff j := Nat.pos_of_ne_zero hcoef
  have hterm : c.coeff j*n^j≤c.eval n := by
    simp only [Polynomial.eval_eq_sum,Polynomial.sum]
    exact Finset.single_le_sum (f := fun k => c.coeff k*n^k) (fun _ _ => Nat.zero_le _) (Polynomial.mem_support_iff.mpr hcoef)
  have hscale : n^j≤c.coeff j*n^j := by
    simpa only [one_mul] using Nat.mul_le_mul_right (n^j) hc
  exact hpow.trans (hscale.trans hterm)

theorem width_bound (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (hhard : ¬∃ S : Word→Word,InFPAdvice i S ∧ ∀ x,R x (S x))
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) (f : Student)
    (hf : ∃ G : Word→Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hshape : StudentShape P r q f) (hwin : StudentWins P r q f) :
    (¬∃ b : ℕ,P.refutationLength=Polynomial.C b) ∧ ∀ n,n≤P.refutationLength.eval n := by
  have hnonconstant : ¬∃ b : ℕ,P.refutationLength=Polynomial.C b := by
    rintro ⟨b,hb⟩
    obtain ⟨F,hF,hFs⟩ := constant_width_refuter i P b hb
    obtain ⟨B,hB,hBs⟩ := uniform_oracle_batch_map i F hF
    let teacher := fun (x : Word) (C : List Word) => C.map (fun y => F (tup [x,y]))
    let T := fun s => B (calls s)
    have hT : InFP i T := uniform_oracle_function_composition i calls B (pure_inFP i _ calls_poly) hB
    have hTs (x : Word) (C : List Word) : T (tup [x,tup C])=tup (teacher x C) := by
      simp only [T,calls,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,
        hBs,List.map_map,Function.comp_def,teacher]
    have hwidth (x : Word) (C : List Word) : (teacher x C).length=C.length ∧
        ∀ z∈teacher x C,z.length=P.refutationLength.eval x.length := by
      refine ⟨by simp only [teacher,List.length_map],?_⟩
      intro z hz
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      exact (hFs x y).1
    have hhonest (x : Word) (C : List Word) (j : ℕ) (hj : j<C.length) :
        P.test x (C.getD j []) ((teacher x C).getD j []) → R x (C.getD j []) := by
      have he : (teacher x C).getD j []=F (tup [x,C.getD j []]) := by
        rw [List.getD_eq_getElem _ _ (by simpa only [teacher,List.length_map] using hj)]
        simp only [teacher,List.getElem_map,List.getD_eq_getElem _ _ hj]
      rw [he]
      exact (hFs x _).2
    apply hhard
    apply advice_honest_teacher_selector i P r q hr hq f hf hshape hwin teacher
      ⟨T,AdviceFunctionEmbedding.uniform i T hT,hTs⟩ hwidth
    intro x C hpass
    obtain ⟨j,hj,hp⟩ := hpass
    refine ⟨C.getD j [],?_,hhonest x C j hj hp⟩
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem _
  exact ⟨hnonconstant,polynomial_dominates P.refutationLength hnonconstant⟩
end StudentTeacher976.Adaptivity.HardGameRefutationWidth
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (hhard : ¬∃ S : Word→Word,InFPAdvice i S ∧ ∀ x,R x (S x))
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) (f : Student)
    (hf : ∃ G : Word→Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hshape : StudentShape P r q f) (hwin : StudentWins P r q f) :
    (¬∃ b : ℕ,P.refutationLength=Polynomial.C b) ∧ ∀ n,n≤P.refutationLength.eval n := HardGameRefutationWidth.width_bound i P hhard r q hr hq f hf hshape hwin
end
