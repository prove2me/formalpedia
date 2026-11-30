-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.residual_quantifier_padding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:03:49.802077+00:00
-- url     : https://prove2.me/submissions/9eb740db-277b-436a-9638-accc09967baa

import Theorems.hex_48.hex_08.Thm_StudentTeacher976_Adaptivity_alternating_quantifier_padding
import Theorems.hex_ee.hex_f2.Thm_StudentTeacher976_Adaptivity_padded_residual_verifier
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup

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
open QAdvFew.PoQOracle
namespace StudentTeacher976.Adaptivity

private theorem padding_pair_injective {x y u v : Word}
    (h : tup [x,y]=tup [u,v]) : x=u ∧ y=v := by
  have hd := congrArg TupleCodec.decodeTuple h
  simpa only [TupleCodec.decode_tup,List.cons.injEq,and_true] using hd

theorem altLen_trim {short long : List ℕ} (hrel : List.Forall₂ (·≤·) short long)
    (start : Bool) (P : List Word → Prop) :
    AvgPHETH.AltLen long start
      (fun ys => P (List.zipWith (fun n w => w.take n) short ys)) ↔
      AvgPHETH.AltLen short start P :=
  alternating_quantifier_padding short long hrel start P

private theorem altLen_constant (lengths : List ℕ) (start : Bool) (P : Prop) :
    AvgPHETH.AltLen lengths start (fun _ => P) ↔ P := by
  induction lengths generalizing start with
  | nil => rfl
  | cons n ns ih =>
    cases start with
    | false =>
      simp only [AvgPHETH.AltLen, ih]
      exact ⟨fun h => h (List.replicate n false) (by simp), fun h _ _ => h⟩
    | true =>
      simp only [AvgPHETH.AltLen, ih]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨List.replicate n false, by simp, h⟩⟩

private theorem polynomial_mono (p : Polynomial ℕ) {n m : ℕ} (h : n ≤ m) : p.eval n ≤ p.eval m := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private theorem pair_length (x y : Word) : (tup [x, y]).length = 2 * x.length + 2 * y.length + 4 := by
  have hbits : ∀ u : Word, (u.flatMap fun b => [true, b]).length = 2 * u.length := by
    intro u
    induction u with
    | nil => simp
    | cons b u ih => simp [ih]; omega
  simp [tup, hbits]
  omega

 theorem polynomial_lengths_mono (ps : List (Polynomial ℕ)) {n m : ℕ} (hnm : n ≤ m) :
    List.Forall₂ (· ≤ ·) (ps.map fun p => p.eval n) (ps.map fun p => p.eval m) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih => exact .cons (polynomial_mono p hnm) ih

private theorem altLen_dual (lengths : List ℕ) (start : Bool) (V : List Word → Prop) :
    (¬ AvgPHETH.AltLen lengths start V) ↔
      AvgPHETH.AltLen lengths (!start) (fun ys => ¬ V ys) := by
  classical
  induction lengths generalizing start V with
  | nil => simp [AvgPHETH.AltLen]
  | cons n ns ih =>
    cases start with
    | false =>
      simp only [AvgPHETH.AltLen, Bool.not_false, not_forall, exists_prop]
      apply exists_congr
      intro y
      apply and_congr_right
      intro hy
      exact ih true _
    | true =>
      simp only [AvgPHETH.AltLen, Bool.not_true, not_exists, not_and]
      apply forall_congr'
      intro y
      apply imp_congr_right
      intro hy
      exact ih false _

private theorem pair_exists_prop (x y : Word) (P : Word → Word → Prop) :
    (∃ a b : Word, tup [x, y] = tup [a, b] ∧ P a b) ↔ P x y := by
  constructor
  · rintro ⟨a, b, hab, hP⟩
    obtain ⟨ha, hb⟩ := padding_pair_injective hab
    simpa [← ha, ← hb] using hP
  · intro hP; exact ⟨x, y, rfl, hP⟩

end StudentTeacher976.Adaptivity

open StudentTeacher976.Adaptivity

theorem solution (i : ℕ) (hi : 0 < i) (V : OTM) (clock : Polynomial ℕ)
    (ps : List (Polynomial ℕ)) (hlen : ps.length = i)
    (htotal : ∀ s : Word, (V.result (fun _ => false) s (clock.eval s.length)).isSome) :
    {s | ∃ x y : Word, s = tup [x, y] ∧
      ¬ AvgPHETH.AltLen (ps.map fun b => b.eval x.length) false
        (fun ys => V.result (fun _ => false) (tup (x :: y :: ys))
          (clock.eval (tup (x :: y :: ys)).length) = some true)} ∈ StudentTeacher976.Adaptivity.Sigma i := by
  classical
  obtain ⟨M, bound, hMtotal, hcorrect⟩ := padded_residual_verifier V clock ps htotal
  let F : Word → Word → List Word → Prop := fun x y ys =>
    V.result (fun _ => false) (tup (x :: y :: ys)) (clock.eval (tup (x :: y :: ys)).length) = some true
  refine ⟨M, bound, ps, hlen, hMtotal, ?_⟩
  intro s
  change (∃ x y : Word, s = tup [x, y] ∧
      ¬ AvgPHETH.AltLen (ps.map fun b => b.eval x.length) false (F x y)) ↔
    AvgPHETH.AltLen (ps.map fun b => b.eval s.length) true
      (fun ys => M.result (fun _ => false) (tup (s :: ys)) (bound.eval (tup (s :: ys)).length) = some true)
  by_cases hpair : ∃ x y : Word, s = tup [x, y]
  · obtain ⟨x, y, rfl⟩ := hpair
    have hpred : (fun ys => M.result (fun _ => false) (tup (tup [x, y] :: ys))
        (bound.eval (tup (tup [x, y] :: ys)).length) = some true) =
        (fun ys => ¬ F x y (List.zipWith (fun n w => w.take n) (ps.map fun b => b.eval x.length) ys)) := by
      funext ys
      apply propext
      rw [hcorrect]
      exact pair_exists_prop x y _
    rw [pair_exists_prop, hpred]
    have hxlen : x.length ≤ (tup [x, y]).length := by rw [pair_length]; omega
    have htrim := altLen_trim (polynomial_lengths_mono ps hxlen) true (fun ys => ¬ F x y ys)
    exact (altLen_dual _ false (F x y)).trans htrim.symm
  · have hpred : (fun ys => M.result (fun _ => false) (tup (s :: ys))
        (bound.eval (tup (s :: ys)).length) = some true) = (fun _ : List Word => False) := by
      funext ys
      apply propext
      rw [hcorrect]
      constructor
      · rintro ⟨x, y, hxy, hn⟩; exact hpair ⟨x, y, hxy⟩
      · exact False.elim
    rw [hpred, altLen_constant]
    constructor
    · rintro ⟨x, y, hxy, hn⟩; exact hpair ⟨x, y, hxy⟩
    · exact False.elim
end
