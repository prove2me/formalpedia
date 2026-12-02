-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.fixed_presentations_with_zero_and_growing_refutation_width
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T16:27:51.397592+00:00
-- url     : https://prove2.me/submissions/6eb5b910-e7c4-4d60-9675-494fdfdaed35

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_5c.hex_ed.Thm_StudentTeacher976_Adaptivity_two_round_refinement_characterization
import Theorems.hex_4e.hex_a6.Thm_StudentTeacher976_Adaptivity_delta_uniform_guarded_preimage
import Theorems.hex_36.hex_22.Thm_StudentTeacher976_Adaptivity_uniform_winning_presentations_of_hard_relations_have_linear_refutation_width
import Theorems.hex_92.hex_b4.Thm_StudentTeacher976_Adaptivity_eventual_resource_embedding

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
namespace StudentTeacher976.Adaptivity.AdviceSelectorsViaAdvisedGames
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def pairArgument (s : Word) : Word := tup [field s 0,field s 1]
def triple (s : Word) : Word := tup [field s 0,field s 1,field s 2]
def guard (s : Word) : Bool := decide (triple s=s)
theorem pairArgument_poly : ComputableTidilyInPolyTime pairArgument encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  unfold pairArgument
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem triple_poly : ComputableTidilyInPolyTime triple encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  unfold triple
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem guard_poly : ComputableTidilyInPolyTime guard encBits encBool := by
  have ht := triple_poly
  unfold guard
  fun_prop

private theorem pair_mem (T : SearchRelation) (x y : Word) :
    (∃ a z,tup [x,y]=tup [a,z] ∧ T a z) ↔ T x y := by
  constructor
  · rintro ⟨a,z,he,hT⟩
    have hd := congrArg TupleCodec.decodeTuple he
    simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
    obtain ⟨rfl,rfl⟩ := hd
    exact hT
  · exact fun hT => ⟨x,y,rfl,hT⟩

theorem triple_graph (i : ℕ) (T : SearchRelation)
    (hT : {s | ∃ x y,s=tup [x,y] ∧ T x y}∈Delta i) :
    {s | ∃ x y z,s=tup [x,y,z] ∧ T x y}∈Delta i := by
  have h := delta_uniform_guarded_preimage i _ hT pairArgument
    (pure_inFP i _ pairArgument_poly) guard guard_poly
  have heq : {s | guard s=true ∧ pairArgument s∈{u | ∃ x y,u=tup [x,y] ∧ T x y}}=
      {s | ∃ x y z,s=tup [x,y,z] ∧ T x y} := by
    ext s
    constructor
    · rintro ⟨hg,hp⟩
      have hs : triple s=s := by simpa [guard] using hg
      exact ⟨field s 0,field s 1,field s 2,hs.symm,(pair_mem T _ _).mp hp⟩
    · rintro ⟨x,y,z,rfl,hTxy⟩
      refine ⟨by simp [guard,triple,field,TupleCodec.decode_tup],?_⟩
      change ∃ a w,pairArgument (tup [x,y,z])=tup [a,w] ∧ T a w
      exact ⟨x,y,by simp [pairArgument,field,TupleCodec.decode_tup],hTxy⟩
  rwa [heq] at h

theorem upper (i : ℕ) (T : SearchRelation)
    (hT : {s | ∃ x y,s=tup [x,y] ∧ T x y}∈Delta i)
    (htotal : ∀ x,∃ y,T x y) (b : Polynomial ℕ)
    (hbound : ∀ x y,T x y → y.length≤b.eval x.length) :
    T∈ST i (fun _ => 2) (fun _ => 1) := by
  let P : RefutablePresentation i T :=
    { answerBound := b
      refutationLength := 0
      test := fun x y _ => T x y
      efficient := triple_graph i T hT
      total := htotal
      bounded := hbound
      represents := by
        intro x y
        constructor
        · exact fun h _ _ => h
        · exact fun h => h [] (by simp) }
  apply (two_round_refinement_characterization i T).mpr
  refine ⟨P,0,(fun x y (_ : Word) => T x y),(fun _ => []),
    pure_inFP i _ (ComputableTidilyInPolyTime.const []),triple_graph i T hT,?_,?_⟩
  · exact fun _ _ _ _ h => h
  · intro x hbad
    obtain ⟨y,hy⟩ := htotal x
    exact ⟨y,[],by simp,hy⟩


end StudentTeacher976.Adaptivity.AdviceSelectorsViaAdvisedGames
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.FixedPresentationWidthGap
open QAdvFew.PoQOracle Turing.MultiTapeTM

theorem gap (i : ℕ) (R : SearchRelation)
    (hR : {s | ∃ x y,s=tup [x,y] ∧ R x y}∈Delta i)
    (htotal : ∀ x,∃ y,R x y) (b : Polynomial ℕ)
    (hbound : ∀ x y,R x y → y.length≤b.eval x.length)
    (hhard : ¬∃ S : Word→Word,InFP i S ∧ ∀ x,R x (S x)) :
    ∃ P Q : RefutablePresentation i R,
      P.refutationLength=0 ∧
      (¬∃ c : ℕ,Q.refutationLength=Polynomial.C c) ∧
      (∀ n,n≤Q.refutationLength.eval n) ∧
      (∀ r q : ℕ→ℕ,PolyTimeLength r → PolyTimeLength q →
        ¬∃ f : Student,UniformStudent i f ∧ StudentShape P r q f ∧ StudentWins P r q f) ∧
      (∃ f : Student,UniformStudent i f ∧ StudentShape Q (fun _ => 2) (fun _ => 1) f ∧
        StudentWins Q (fun _ => 2) (fun _ => 1) f) ∧
      ∀ r q : ℕ→ℕ,AdmissibleRounds r → AdmissibleQueries q →
        ∃ f : Student,UniformStudent i f ∧ StudentShape Q r q f ∧ StudentWins Q r q f := by
  obtain ⟨Q,f,hf,hs,hw⟩ := AdviceSelectorsViaAdvisedGames.upper i R hR htotal b hbound
  have hr2 : PolyTimeLength (fun _ => 2) :=
    pure_inFP 0 _ (ComputableTidilyInPolyTime.const (List.replicate 2 true))
  have hq1 : PolyTimeLength (fun _ => 1) :=
    pure_inFP 0 _ (ComputableTidilyInPolyTime.const (List.replicate 1 true))
  have hwidth := uniform_winning_presentations_of_hard_relations_have_linear_refutation_width
    i Q hhard (fun _ => 2) (fun _ => 1) hr2 hq1 f hf hs hw
  let P : RefutablePresentation i R :=
    { answerBound := b
      refutationLength := 0
      test := fun x y _ => R x y
      efficient := AdviceSelectorsViaAdvisedGames.triple_graph i R hR
      total := htotal
      bounded := hbound
      represents := by
        intro x y
        constructor
        · exact fun h _ _ => h
        · exact fun h => h [] (by simp) }
  refine ⟨P,Q,rfl,hwidth.1,hwidth.2,?_,⟨f,hf,hs,hw⟩,?_⟩
  · intro r q hr hq hstudent
    obtain ⟨g,hg,hsg,hwg⟩ := hstudent
    have hn := (uniform_winning_presentations_of_hard_relations_have_linear_refutation_width
      i P hhard r q hr hq g hg hsg hwg).1
    exact hn ⟨0,by simp [P]⟩
  · intro r q hr hq
    obtain ⟨ε,hε,hrbound⟩ := hr.2.2.2
    have hrpos (n : ℕ) : 1≤resource r n := by
      exact (hrbound (max 1 n) (by omega)).1
    have hqpos (n : ℕ) : 1≤resource q n := by
      exact hq.2.1 (max 1 n) (by omega)
    obtain ⟨N,hN⟩ := hr.2.2.1 1
    apply eventual_resource_embedding i Q (fun _ => 2) (fun _ => 1) r q hr2 hq1 hr.1 hq.1
      hrpos hqpos N ?_ f hf hs hw
    intro n hn
    refine ⟨?_,by simpa only [resource] using hqpos n⟩
    have h := hN (max 1 n) (hn.trans (Nat.le_max_right 1 n))
    exact h
end StudentTeacher976.Adaptivity.FixedPresentationWidthGap
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation)
    (hR : {s | ∃ x y,s=tup [x,y] ∧ R x y}∈Delta i)
    (htotal : ∀ x,∃ y,R x y) (b : Polynomial ℕ)
    (hbound : ∀ x y,R x y → y.length≤b.eval x.length)
    (hhard : ¬∃ S : Word→Word,InFP i S ∧ ∀ x,R x (S x)) :
    ∃ P Q : RefutablePresentation i R,
      P.refutationLength=0 ∧
      (¬∃ c : ℕ,Q.refutationLength=Polynomial.C c) ∧
      (∀ n,n≤Q.refutationLength.eval n) ∧
      (∀ r q : ℕ→ℕ,PolyTimeLength r → PolyTimeLength q →
        ¬∃ f : Student,UniformStudent i f ∧ StudentShape P r q f ∧ StudentWins P r q f) ∧
      (∃ f : Student,UniformStudent i f ∧ StudentShape Q (fun _ => 2) (fun _ => 1) f ∧
        StudentWins Q (fun _ => 2) (fun _ => 1) f) ∧
      ∀ r q : ℕ→ℕ,AdmissibleRounds r → AdmissibleQueries q →
        ∃ f : Student,UniformStudent i f ∧ StudentShape Q r q f ∧ StudentWins Q r q f := FixedPresentationWidthGap.gap i R hR htotal b hbound hhard
end
