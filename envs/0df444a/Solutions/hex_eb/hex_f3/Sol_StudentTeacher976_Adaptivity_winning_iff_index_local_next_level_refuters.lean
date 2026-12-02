-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.winning_iff_index_local_next_level_refuters
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T11:51:32.439795+00:00
-- url     : https://prove2.me/submissions/3f3557e6-1046-474a-9b0b-000136748c14

import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_ef.hex_e0.Thm_StudentTeacher976_Adaptivity_finite_honest_causal_teacher_extension
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition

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
namespace StudentTeacher976.Adaptivity.FiniteTeacherConstraintData
open QAdvFew.PoQOracle
open AdviceTeacherData (field)

def argument (x : Word) (t : ℕ) (H : List (List Word)) (C : List Word) : Word :=
  tup [x,List.replicate (t+1) true,tup (H.map tup),tup C]

theorem argument_inj (x a : Word) (t u : ℕ) (H K : List (List Word)) (C D : List Word)
    (h : argument x t H C=argument a u K D) : x=a ∧ t=u ∧ H=K ∧ C=D := by
  have hd := congrArg TupleCodec.decodeTuple h
  simp only [argument,TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
  obtain ⟨hx,hn,hH,hC⟩ := hd
  have ht := congrArg List.length hn
  simp only [List.length_replicate] at ht
  have hh := congrArg (fun w => (TupleCodec.decodeTuple w).map TupleCodec.decodeTuple) hH
  simp only [TupleCodec.decode_tup,List.map_map,Function.comp_def,List.map_id_fun] at hh
  have hc := congrArg TupleCodec.decodeTuple hC
  simp only [TupleCodec.decode_tup] at hc
  exact ⟨hx,by omega,by simpa using hh,hc⟩

def indexed (f : Student) (q : ℕ→ℕ) (x : Word) (t : ℕ) (H : List (List Word)) : List Word :=
  (List.range (resource q x.length)).map fun j => (f x t H).getD j []

theorem indexed_length (f : Student) (q : ℕ→ℕ) (x : Word) (t : ℕ) (H : List (List Word)) :
    (indexed f q x t H).length=resource q x.length := by simp [indexed]

theorem indexed_get (f : Student) (q : ℕ→ℕ) (x : Word) (t : ℕ) (H : List (List Word))
    (j : ℕ) (hj : j<resource q x.length) :
    (indexed f q x t H).getD j []=(f x t H).getD j [] := by
  rw [List.getD_eq_getElem _ _ (by simpa only [indexed_length] using hj)]
  simp only [indexed,List.getElem_map,List.getElem_range]

def tableValue (H : List (List Word)) (s : Word) : List Word :=
  H.getD ((field s 1).length-1) []

theorem tableValue_argument (H : List (List Word)) (x : Word) (t : ℕ)
    (K : List (List Word)) (C : List Word) : tableValue H (argument x t K C)=H.getD t [] := by
  simp only [tableValue,argument,field,TupleCodec.decode_tup,List.getD_cons_succ,
    List.getD_cons_zero,List.length_replicate,Nat.add_sub_cancel]
end StudentTeacher976.Adaptivity.FiniteTeacherConstraintData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalUniversalCharacterization

abbrev Teacher := Word → ℕ → List (List Word) → List Word

def run (teacher : Teacher) (x : Word) : ℕ → List (List Word)
  | 0 => []
  | t+1 => let H := run teacher x t; H ++ [teacher x t H]

theorem run_length (teacher : Teacher) (x : Word) (t : ℕ) :
    (run teacher x t).length=t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run,List.length_append,List.length_cons,List.length_nil,ih]

theorem run_take (teacher : Teacher) (x : Word) (s t : ℕ) (hst : s≤t) :
    (run teacher x t).take s=run teacher x s := by
  induction t with
  | zero =>
    have hs : s=0 := by omega
    subst s
    rfl
  | succ t ih =>
    by_cases hs : s=t+1
    · subst s
      exact List.take_of_length_le (by rw [run_length])
    · rw [run,List.take_append_of_le_length (by rw [run_length];omega)]
      exact ih (by omega)

theorem run_get (teacher : Teacher) (x : Word) (s t : ℕ) (hst : s<t) :
    (run teacher x t).getD s []=teacher x s (run teacher x s) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hs : s=t
    · subst s
      rw [run,List.getD_append_right _ _ _ _ (by rw [run_length])]
      simp only [run_length,Nat.sub_self,List.getD_cons_zero]
    · rw [run,List.getD_append _ _ _ _ (by rw [run_length];omega)]
      exact ih (by omega)

theorem run_eq_rec (teacher : Teacher) (x : Word) :
    run teacher x=Nat.rec [] (fun t past => past ++ [teacher x t past]) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simpa only [run,ih]

theorem run_shape {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (q : ℕ→ℕ) (teacher : Teacher)
    (hlegal : ∀ x t H,(teacher x t H).length=resource q x.length ∧
      ∀ z∈teacher x t H,z.length=P.refutationLength.eval x.length)
    (x : Word) (t : ℕ) :
    HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) (run teacher x t) := by
  induction t with
  | zero => exact ⟨rfl,by simp [run]⟩
  | succ t ih =>
    refine ⟨run_length teacher x _,?_⟩
    intro B hB
    rcases List.mem_append.mp hB with hp | hn
    · exact ih.2 B hp
    · have he : B=teacher x t (run teacher x t) := by simpa only [List.mem_singleton] using hn
      rw [he]
      exact hlegal x t _

end StudentTeacher976.Adaptivity.CausalUniversalCharacterization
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
namespace StudentTeacher976.Adaptivity.IndexLocalTeacherData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open FiniteTeacherConstraintData

abbrev Refuter := Word→ℕ→ℕ→Word→Word
def indexHistory (j : ℕ) : List (List Word) := [[List.replicate (j+1) true]]
def record (x : Word) (t j : ℕ) (y : Word) : Word := argument x t (indexHistory j) [y]
def value (H : List (List Word)) (s : Word) : List Word :=
  [((H.getD ((field s 1).length-1) []).getD
    ((field (field (field s 2) 0) 0).length-1) [])]

theorem value_record (H : List (List Word)) (x : Word) (t j : ℕ) (y : Word) :
    value H (record x t j y)=[(H.getD t []).getD j []] := by
  simp only [value,record,argument,indexHistory,List.map_cons,List.map_nil,field,
    TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,List.length_replicate,
    Nat.add_sub_cancel]

def adapt (s : Word) : Word :=
  tup [field s 0,field s 1,tup [tup [field s 2]],tup [field s 3]]
theorem adapt_poly : ComputableTidilyInPolyTime adapt encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  have h3 := field_poly 3
  have hinner : ComputableTidilyInPolyTime (fun s : Word => tup [field s 2]) encBits encBits :=
    TupleCodec.encode_poly.comp (h2.cons' (ComputableTidilyInPolyTime.const []))
  have hindex : ComputableTidilyInPolyTime (fun s : Word => tup [tup [field s 2]]) encBits encBits :=
    TupleCodec.encode_poly.comp (hinner.cons' (ComputableTidilyInPolyTime.const []))
  have hC : ComputableTidilyInPolyTime (fun s : Word => tup [field s 3]) encBits encBits :=
    TupleCodec.encode_poly.comp (h3.cons' (ComputableTidilyInPolyTime.const []))
  unfold adapt
  exact TupleCodec.encode_poly.comp (h0.cons' (h1.cons' (hindex.cons' (hC.cons'
    (ComputableTidilyInPolyTime.const [])))))

theorem adapt_encoded (x : Word) (t j : ℕ) (y : Word) :
    adapt (tup [x,List.replicate (t+1) true,List.replicate (j+1) true,y])=record x t j y := by
  simp only [adapt,record,argument,indexHistory,List.map_cons,List.map_nil,field,
    TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ]

def batch (Z : Refuter) (f : Student) (q : ℕ→ℕ)
    (x : Word) (t : ℕ) (H : List (List Word)) : List Word :=
  (List.range (resource q x.length)).map fun j => Z x t j ((f x t H).getD j [])

theorem batch_length (Z : Refuter) (f : Student) (q : ℕ→ℕ)
    (x : Word) (t : ℕ) (H : List (List Word)) :
    (batch Z f q x t H).length=resource q x.length := by simp only [batch,List.length_map,List.length_range]

theorem batch_get (Z : Refuter) (f : Student) (q : ℕ→ℕ)
    (x : Word) (t : ℕ) (H : List (List Word)) (j : ℕ) (hj : j<resource q x.length) :
    (batch Z f q x t H).getD j []=Z x t j ((f x t H).getD j []) := by
  rw [List.getD_eq_getElem _ _ (by simpa only [batch_length] using hj)]
  simp only [batch,List.getElem_map,List.getElem_range]

theorem batch_legal {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (Z : Refuter) (hZ : ∀ x t j y,(Z x t j y).length=P.refutationLength.eval x.length)
    (f : Student) (q : ℕ→ℕ) (x : Word) (t : ℕ) (H : List (List Word)) :
    (batch Z f q x t H).length=resource q x.length ∧
      ∀ z∈batch Z f q x t H,z.length=P.refutationLength.eval x.length := by
  refine ⟨batch_length Z f q x t H,?_⟩
  intro z hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  exact hZ x t j _
end StudentTeacher976.Adaptivity.IndexLocalTeacherData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.IndexLocalAdversary
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open FiniteTeacherConstraintData CausalUniversalCharacterization IndexLocalTeacherData

theorem characterization (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (f : Student) :
    StudentWins P r q f ↔
      ∀ Z : Word→ℕ→ℕ→Word→Word,
        (∃ T : Word→Word,InFP (i+1) T ∧ ∀ x t j y,
          T (tup [x,List.replicate (t+1) true,List.replicate (j+1) true,y])=Z x t j y) →
        (∀ x t j y,(Z x t j y).length=P.refutationLength.eval x.length ∧
          (P.test x y (Z x t j y) → R x y)) →
        ∀ x,
          let H : ℕ→List (List Word) := Nat.rec []
            (fun t past => past ++ [(List.range (resource q x.length)).map
              (fun j => Z x t j ((f x t past).getD j []))])
          ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
            R x ((f x t (H t)).getD j []) := by
  classical
  constructor
  · intro hwin Z hprogram hZ x
    have hlegal := batch_legal P Z (fun a t j y => (hZ a t j y).1) f q
    change ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
      R x ((f x t ((Nat.rec (motive := fun _ : ℕ => List (List Word)) [] (fun u past => past ++ [batch Z f q x u past])) t)).getD j [])
    have hrec (t : ℕ) : run (batch Z f q) x t=Nat.rec []
        (fun u past => past ++ [batch Z f q x u past]) t :=
      congrFun (run_eq_rec (batch Z f q) x) t
    simp only [←hrec]
    obtain ⟨t,ht,j,hj,hp⟩ := hwin x (run (batch Z f q) x (resource r x.length))
      (run_shape P q (batch Z f q) hlegal x _)
    rw [run_take _ x t _ ht.le,run_get _ x t _ ht,batch_get Z f q x t _ j hj] at hp
    exact ⟨t,ht,j,hj,(hZ x t j _).2 hp⟩
  · intro hall x H hH
    by_contra hfail
    have hbad : ∀ t,t<resource r x.length → ∀ j,j<resource q x.length →
        ¬P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j []) := by
      intro t ht j hj hp
      exact hfail ⟨t,ht,j,hj,hp⟩
    let A : Finset Word := (Finset.range (resource r x.length)).biUnion fun t =>
      (Finset.range (resource q x.length)).image fun j =>
        record x t j ((f x t (H.take t)).getD j [])
    have hA : ∀ (a : Word) (t : ℕ) (K : List (List Word)) (C : List Word),
        argument a t K C∈A →
        (value H (argument a t K C)).length=C.length ∧
        (∀ z∈value H (argument a t K C),z.length=P.refutationLength.eval a.length) ∧
        ∀ j,j<C.length →
          P.test a (C.getD j []) ((value H (argument a t K C)).getD j []) → R a (C.getD j []) := by
      intro a t K C ha
      obtain ⟨u,hu,hrow⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hrow
      have hu' : u<resource r x.length := Finset.mem_range.mp hu
      have hv' : v<resource q x.length := Finset.mem_range.mp hv
      obtain ⟨rfl,rfl,rfl,rfl⟩ := argument_inj x a u t (indexHistory v) K
        [((f x u (H.take u)).getD v [])] C he
      have hvcode : value H (argument x u (indexHistory v) [((f x u (H.take u)).getD v [])])=
          [(H.getD u []).getD v []] := value_record H x u v _
      simp only [hvcode]
      have huH : u<H.length := by rwa [hH.1]
      have hs := hH.2 (H.getD u []) (by
        rw [List.getD_eq_getElem _ _ huH]
        exact List.getElem_mem _)
      have hz : ((H.getD u []).getD v []).length=P.refutationLength.eval x.length := by
        apply hs.2
        rw [List.getD_eq_getElem (H.getD u []) [] (by rw [hs.1];exact hv')]
        exact List.getElem_mem _
      refine ⟨rfl,?_,?_⟩
      · intro z hzmem
        have heq := List.mem_singleton.mp hzmem
        rwa [heq]
      · intro j hj hp
        simp only [List.length_singleton] at hj
        have hj0 : j=0 := by omega
        subst j
        simp only [List.getD_cons_zero] at hp
        exact False.elim (hbad u hu' v hv' hp)
    obtain ⟨teacher,T,hT,hTs,hlegal,hhonest,hext⟩ :=
      finite_honest_causal_teacher_extension i P A (value H) hA
    let Z : Refuter := fun a t j y => (teacher a t (indexHistory j) [y]).getD 0 []
    let F := fun s => field (T (adapt s)) 0
    have hF : InFP (i+1) F := uniform_oracle_function_composition (i+1) _ _
      (uniform_oracle_function_composition (i+1) adapt T (pure_inFP (i+1) _ adapt_poly) hT)
      (pure_inFP (i+1) _ (field_poly 0))
    have hFs (a : Word) (t j : ℕ) (y : Word) :
        F (tup [a,List.replicate (t+1) true,List.replicate (j+1) true,y])=Z a t j y := by
      dsimp only [F]
      rw [adapt_encoded]
      change field (T (argument a t (indexHistory j) [y])) 0=_
      simp only [argument]
      rw [hTs]
      simp only [field,TupleCodec.decode_tup,Z]
    have hZ : ∀ a t j y,(Z a t j y).length=P.refutationLength.eval a.length ∧
        (P.test a y (Z a t j y) → R a y) := by
      intro a t j y
      have hrow := hlegal a t (indexHistory j) [y]
      have h0 : 0<(teacher a t (indexHistory j) [y]).length := by rw [hrow.1];simp
      refine ⟨hrow.2 _ ?_,?_⟩
      · change (teacher a t (indexHistory j) [y]).getD 0 []∈teacher a t (indexHistory j) [y]
        rw [List.getD_eq_getElem _ _ h0]
        exact List.getElem_mem _
      · intro hp
        exact hhonest a t (indexHistory j) [y] 0 (by simp) hp
    have hforced (t j : ℕ) (ht : t<resource r x.length) (hj : j<resource q x.length) :
        Z x t j ((f x t (H.take t)).getD j [])=(H.getD t []).getD j [] := by
      have hm : record x t j ((f x t (H.take t)).getD j [])∈A :=
        Finset.mem_biUnion.mpr ⟨t,Finset.mem_range.mpr ht,
          Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩⟩
      have he := hext x t (indexHistory j) [((f x t (H.take t)).getD j [])] hm
      change Z x t j ((f x t (H.take t)).getD j [])=_
      dsimp only [Z]
      rw [he]
      change (value H (record x t j ((f x t (H.take t)).getD j []))).getD 0 []=_
      rw [value_record,List.getD_cons_zero]
    have hbatch (t : ℕ) (ht : t<resource r x.length) :
        batch Z f q x t (H.take t)=H.getD t [] := by
      have htH : t<H.length := by rwa [hH.1]
      have hs := hH.2 (H.getD t []) (by
        rw [List.getD_eq_getElem _ _ htH]
        exact List.getElem_mem _)
      apply List.ext_getElem
      · rw [batch_length,hs.1]
      · intro j hj1 hj2
        have hj : j<resource q x.length := by rwa [batch_length] at hj1
        have he : (batch Z f q x t (H.take t)).getD j []=(H.getD t []).getD j [] :=
          (batch_get Z f q x t _ j hj).trans (hforced t j ht hj)
        simpa only [List.getD_eq_getElem _ _ hj1,List.getD_eq_getElem _ _ hj2] using he
    have hrun : ∀ t,t≤resource r x.length → run (batch Z f q) x t=H.take t := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        have hlt : t<resource r x.length := by omega
        have htH : t<H.length := by rwa [hH.1]
        rw [run,ih (by omega),hbatch t hlt,List.take_succ_eq_append_getElem htH,
          List.getD_eq_getElem _ _ htH]
    obtain ⟨t,ht,j,hj,hR⟩ := hall Z ⟨F,hF,hFs⟩ hZ x
    change R x ((f x t ((Nat.rec (motive := fun _ : ℕ => List (List Word)) [] (fun u past => past ++ [batch Z f q x u past])) t)).getD j []) at hR
    have hrec : run (batch Z f q) x t=Nat.rec []
        (fun u past => past ++ [batch Z f q x u past]) t :=
      congrFun (run_eq_rec (batch Z f q) x) t
    rw [←hrec,hrun t ht.le] at hR
    have htH : t<H.length := by rwa [hH.1]
    have hs := hH.2 (H.getD t []) (by
      rw [List.getD_eq_getElem _ _ htH]
      exact List.getElem_mem _)
    have hz : ((H.getD t []).getD j []).length=P.refutationLength.eval x.length := by
      apply hs.2
      rw [List.getD_eq_getElem (H.getD t []) [] (by rw [hs.1];exact hj)]
      exact List.getElem_mem _
    exact hbad t ht j hj ((P.represents x _).mp hR _ hz)
end StudentTeacher976.Adaptivity.IndexLocalAdversary
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (f : Student) :
    StudentWins P r q f ↔
      ∀ Z : Word→ℕ→ℕ→Word→Word,
        (∃ T : Word→Word,InFP (i+1) T ∧ ∀ x t j y,
          T (tup [x,List.replicate (t+1) true,List.replicate (j+1) true,y])=Z x t j y) →
        (∀ x t j y,(Z x t j y).length=P.refutationLength.eval x.length ∧
          (P.test x y (Z x t j y) → R x y)) →
        ∀ x,
          let H : ℕ→List (List Word) := Nat.rec []
            (fun t past => past ++ [(List.range (resource q x.length)).map
              (fun j => Z x t j ((f x t past).getD j []))])
          ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
            R x ((f x t (H t)).getD j []) := IndexLocalAdversary.characterization i P r q f
end
