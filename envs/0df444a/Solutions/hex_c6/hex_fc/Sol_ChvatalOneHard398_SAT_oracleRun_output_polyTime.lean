-- Prove2me | solution 1 for ChvatalOneHard398.SAT.oracleRun_output_polyTime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:07:14.241059+00:00
-- url     : https://prove2.me/submissions/38b6902b-d441-4d65-bff5-0434a4a38399

import Mathlib
import Definitions.hex_30.hex_7a.Def_ChvatalOneHard398_SAT_Oracle
import Theorems.hex_e3.hex_de.Thm_ChvatalOneHard398_SAT_Bridge_polyTime_of_poly
import Theorems.hex_8a.hex_82.Thm_ChvatalOneHard398_SAT_Bridge_poly_of_polyTime
namespace ChvatalOneHard398.SAT.OracleLoop
open OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open ChvatalOneHard398.SAT.Bridge
section Semantics
variable {I Q O : Type}
def stepFn (A : OracleAlg I Q O) (f : Q → Bool) (x : I) (s : List Bool × Bool) : List Bool × Bool :=
  if s.2 then s else
  match A.next (x, s.1) with
  | .inr _ => (s.1, true)
  | .inl q => (s.1 ++ [f q], false)
def outOf : Q ⊕ O → Option O
  | .inl _ => none
  | .inr o => some o
theorem iterate_done (A : OracleAlg I Q O) (f : Q → Bool) (x : I) (h : List Bool) (k : ℕ) :
    (stepFn A f x)^[k] (h, true) = (h, true) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; simpa [stepFn] using ih
theorem run_eq (A : OracleAlg I Q O) (f : Q → Bool) (x : I) (k : ℕ) (h : List Bool) :
    (oracleRun A f x k h).output =
      (if ((stepFn A f x)^[k] (h, false)).2 then
        outOf (A.next (x, ((stepFn A f x)^[k] (h, false)).1)) else none) := by
  induction k generalizing h with
  | zero => simp [oracleRun]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    rcases hn : A.next (x, h) with q | o
    · have hs : stepFn A f x (h, false) = (h ++ [f q], false) := by simp [stepFn, hn]
      rw [hs, ← ih]
      simp only [oracleRun, hn]
    · have hs : stepFn A f x (h, false) = (h, true) := by simp [stepFn, hn]
      rw [hs, iterate_done]
      simp only [oracleRun, hn, outOf, if_true]
theorem stepFn_length (A : OracleAlg I Q O) (f : Q → Bool) (x : I) (s : List Bool × Bool) :
    (stepFn A f x s).1.length ≤ s.1.length + 1 := by
  unfold stepFn
  split
  · omega
  · split <;> simp
end Semantics
section PolyLemmas
theorem of_eq {α β : Type} [Coding α] [Coding β] {f g : α → β} (h : Poly f) (e : ∀ a, f a = g a) :
    Poly g := by
  have : f = g := funext e
  exact this ▸ h
theorem comp' {α β γ : Type} [Coding α] [Coding β] [Coding γ] {f : β → γ} {g : α → β} {h : α → γ}
    (hf : Poly f) (hg : Poly g) (e : ∀ a, f (g a) = h a) : Poly h :=
  of_eq (Poly.comp hf hg) e
theorem app {α : Type} [Coding α] {β : Type} [Coding β] [Inhabited β] {f g : α → List β}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => f a ++ g a) :=
  Poly.comp Poly.list_append (Poly.pair hf hg)
theorem bits_poly : Poly (fun n : ℕ => n.bits) :=
  ⟨BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩
theorem bit_poly : Poly (fun b : Bool => bit b) := by
  have h := Poly.ite (p := fun b : Bool => b) (Poly.identity)
    (Automatic.Poly.const (α := Bool) (1 : Sym)) (Automatic.Poly.const (α := Bool) (0 : Sym))
  refine (show (fun b : Bool => bit b) = (fun b : Bool => if b then (1 : Sym) else 0) from ?_) ▸ h
  funext b; cases b <;> rfl
theorem encNat_poly : Poly (fun n : ℕ => encNat n) := by
  have h : Poly (fun n : ℕ => n.bits.map (fun b => bit b)) :=
    Poly.list_map (f := fun (_ : ℕ) (b : Bool) => bit b) (Poly.comp bit_poly Poly.snd) bits_poly
  refine (show (fun n : ℕ => encNat n) = (fun n : ℕ => n.bits.map (fun b => bit b)) from ?_) ▸ h
  funext n; simp only [encNat, QMCNumericRuntime.encodeNat_eq_bits]
def bit0T : Transducer where
  Q := Bool
  initial := false
  next q b := if q then (true, []) else (true, [b])
  finish _ := []
theorem symBit0_poly : Poly (fun s : Sym => decide (s.val % 2 = 1)) :=
  ⟨bit0T.program.of_word (fun s => by
    change bit0T.run false (symCode s) = [decide (s.val % 2 = 1)]
    fin_cases s <;> rfl)⟩
theorem headBit0_poly {α : Type} [Coding α] {w : α → List Sym} (hw : Poly w) :
    Poly (fun a => decide (((w a).head?.getD 0).val % 2 = 1)) :=
  Poly.comp symBit0_poly (Poly.list_head_comp 0 hw)
theorem frame_poly {α : Type} [Coding α] {w : α → List Sym} (hw : Poly w) :
    Poly (fun a => frame (w a)) := by
  unfold frame
  exact app (app (Poly.comp encNat_poly (Poly.comp Poly.list_length hw)) (Automatic.Poly.const _)) hw
theorem rep_length_poly {α : Type} [Coding α] {w : α → List Sym} (hw : Poly w) :
    Poly (fun a => List.replicate (w a).length ()) := by
  have h : Poly (fun a => (w a).map (fun (_ : Sym) => ())) :=
    Poly.list_map (f := fun (_ : α) (_ : Sym) => ()) (Automatic.Poly.const _) hw
  refine (show (fun a => List.replicate (w a).length ()) = (fun a => (w a).map (fun (_ : Sym) => ()))
    from ?_) ▸ h
  funext a; simp
theorem rep_poly {α : Type} [Coding α] {L : α → ℕ} (hL : Poly (fun a => List.replicate (L a) ()))
    (p : Polynomial ℕ) : Poly (fun a => List.replicate (p.eval (L a)) ()) := by
  induction p using Polynomial.induction_on with
  | C c => exact of_eq (Automatic.Poly.const (α := α) (List.replicate c ())) (fun a => by simp)
  | add p q hp hq =>
    exact of_eq (app hp hq) (fun a => by rw [Polynomial.eval_add, List.replicate_append_replicate])
  | monomial n c ih =>
    have h : Poly (fun a => (List.replicate ((Polynomial.C c * Polynomial.X ^ n).eval (L a)) ()).flatMap
        (fun (_ : Unit) => List.replicate (L a) ())) :=
      Poly.list_flatMap (f := fun a (_ : Unit) => List.replicate (L a) ()) (Poly.comp hL Poly.fst) ih
    have he : ∀ m k : ℕ, (List.replicate m ()).flatMap (fun (_ : Unit) => List.replicate k ()) =
        List.replicate (m * k) () := by
      intro m k
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [List.replicate_succ, List.flatMap_cons, ihm, List.replicate_append_replicate, Nat.succ_mul,
          add_comm]
    simp only [he] at h
    refine (show (fun a => List.replicate ((Polynomial.C c * Polynomial.X ^ (n+1)).eval (L a)) ()) =
      (fun a => List.replicate ((Polynomial.C c * Polynomial.X ^ n).eval (L a) * L a) ()) from ?_) ▸ h
    funext a; simp [pow_succ, mul_assoc]
end PolyLemmas
section Main
variable {I Q O : Type} (ei : I → List Sym) (eq : Q → List Sym) (eo : O → List Sym)
  (A : OracleAlg I Q O) (f : Q → Bool) (default : O)
def op (p : (Coded ei × (List Bool × Bool)) × Unit) : Coded ei × (List Bool × Bool) :=
  (p.1.1, stepFn A f p.1.1.val p.1.2)
def oOf (r : Q ⊕ O) : O := (outOf r).getD default
def qOf (q0 : Q) : Q ⊕ O → Q
  | .inl q => q
  | .inr _ => q0
theorem encBool_poly : Poly (fun b : Bool => encBool b) :=
  of_eq (Automatic.Poly.ite (p := fun b : Bool => b) Poly.identity
    (Automatic.Poly.const (α := Bool) [(1 : Sym)]) (Automatic.Poly.const (α := Bool) [(0 : Sym)]))
    (fun b => by cases b <;> rfl)
theorem mkIn_poly :
    Poly (fun p : Coded ei × List Bool => (⟨(p.1.val, p.2)⟩ : Coded (encStepIn ei))) := by
  apply coded_mk_poly
  have hx : Poly (fun p : Coded ei × List Bool => ei p.1.val) := comp' (coded_val_poly ei) Poly.fst (fun _ => rfl)
  have hfm : Poly (fun p : Coded ei × List Bool => p.2.flatMap (fun b => frame (encBool b))) :=
    Poly.list_flatMap (f := fun (_ : Coded ei × List Bool) (b : Bool) => frame (encBool b))
      (frame_poly (Poly.comp encBool_poly Poly.snd)) Poly.snd
  have hl : Poly (fun p : Coded ei × List Bool => encList encBool p.2) := by
    unfold encList
    exact app (app (Poly.comp encNat_poly (Poly.comp Poly.list_length Poly.snd))
      (Automatic.Poly.const _)) hfm
  exact app (frame_poly hx) hl
variable {ei eq eo A}
theorem word_poly (hA : PolyTime (encStepIn ei) (encStepOut eq eo) A.next) :
    Poly (fun p : Coded ei × List Bool => encStepOut eq eo (A.next (p.1.val, p.2))) :=
  comp' (coded_val_poly (encStepOut eq eo)) (comp' (poly_of_polyTime hA) (mkIn_poly ei) (fun _ => rfl))
    (fun _ => rfl)
theorem isOut_spec (r : Q ⊕ O) :
    decide (((encStepOut eq eo r).head?.getD 0).val % 2 = 1) = r.isRight := by
  cases r <;> rfl
theorem encBool_spec (b : Bool) : decide (((encBool b).head?.getD 0).val % 2 = 1) = b := by
  cases b <;> rfl
theorem isOut_poly (hA : PolyTime (encStepIn ei) (encStepOut eq eo) A.next) :
    Poly (fun p : Coded ei × List Bool => (A.next (p.1.val, p.2)).isRight) :=
  of_eq (headBit0_poly (word_poly hA)) (fun p => isOut_spec _)
theorem ans_exists (hA : PolyTime (encStepIn ei) (encStepOut eq eo) A.next)
    (hf : PolyTime eq encBool f) :
    ∃ ans : Coded ei × List Bool → Bool, Poly ans ∧
      ∀ p q, A.next (p.1.val, p.2) = .inl q → ans p = f q := by
  rcases isEmpty_or_nonempty Q with hQ | ⟨⟨q0⟩⟩
  · exact ⟨fun _ => false, Automatic.Poly.const _, fun _ q _ => isEmptyElim q⟩
  · have hq : Poly (fun p : Coded ei × List Bool => (⟨qOf q0 (A.next (p.1.val, p.2))⟩ : Coded eq)) := by
      apply coded_mk_poly
      refine of_eq (Automatic.Poly.ite (isOut_poly hA) (Automatic.Poly.const (eq q0))
        (Poly.comp Poly.list_tail (word_poly hA))) ?_
      intro p
      rcases A.next (p.1.val, p.2) with q | o <;> rfl
    have hb : Poly (fun p : Coded ei × List Bool => encBool (f (qOf q0 (A.next (p.1.val, p.2))))) :=
      comp' (coded_val_poly encBool) (comp' (poly_of_polyTime hf) hq (fun _ => rfl)) (fun _ => rfl)
    refine ⟨_, headBit0_poly hb, fun p q hpq => ?_⟩
    rw [encBool_spec, hpq]
    rfl
theorem op_poly (hA : PolyTime (encStepIn ei) (encStepOut eq eo) A.next)
    (hf : PolyTime eq encBool f) : Poly (op ei A f) := by
  obtain ⟨ans, hans, hspec⟩ := ans_exists f hA hf
  have hproj : Poly (fun p : (Coded ei × (List Bool × Bool)) × Unit => (p.1.1, p.1.2.1)) :=
    Poly.pair (Poly.comp Poly.fst Poly.fst) (Poly.comp Poly.fst (Poly.comp Poly.snd Poly.fst))
  have hd : Poly (fun p : (Coded ei × (List Bool × Bool)) × Unit => p.1.2.2) :=
    Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst)
  have hx : Poly (fun p : (Coded ei × (List Bool × Bool)) × Unit => p.1.1) := Poly.comp Poly.fst Poly.fst
  have hh : Poly (fun p : (Coded ei × (List Bool × Bool)) × Unit => p.1.2.1) :=
    Poly.comp Poly.fst (Poly.comp Poly.snd Poly.fst)
  have ho := Poly.comp (isOut_poly hA) hproj
  have ha := Poly.comp hans hproj
  have hthen : Poly (fun p : (Coded ei × (List Bool × Bool)) × Unit => (p.1.1, (p.1.2.1, true))) :=
    Poly.pair hx (Poly.pair hh (Automatic.Poly.const _))
  have helse : Poly (fun p : (Coded ei × (List Bool × Bool)) × Unit =>
      (p.1.1, (p.1.2.1 ++ [ans (p.1.1, p.1.2.1)], false))) :=
    Poly.pair hx (Poly.pair (app hh (Poly.comp Poly.list_cons (Poly.pair ha (Automatic.Poly.const _))))
      (Automatic.Poly.const _))
  refine of_eq (Automatic.Poly.ite hd Poly.fst (Automatic.Poly.ite ho hthen helse)) ?_
  rintro ⟨⟨x, h, d⟩, u⟩
  cases d
  · simp only [op, stepFn, Bool.false_eq_true, if_false]
    rcases hn : A.next (x.val, h) with q | o
    · simp only [Sum.isRight_inl, Bool.false_eq_true, if_false, hspec (x, h) q hn]
    · simp only [Sum.isRight_inr, if_true]
  · simp [op, stepFn]
theorem op_len (b : Coded ei × (List Bool × Bool)) (a : Unit) :
    (enc (op ei A f (b, a))).length ≤ (enc b).length + 6 * (2 * (enc a).length + 1) := by
  obtain ⟨x, h, d⟩ := b
  have hl := stepFn_length A f x.val (h, d)
  dsimp only at hl
  change (encodePair (enc : Coded ei → List Bool) (encodePair (encodeList encodeBool) encodeBool)
      (x, stepFn A f x.val (h, d))).length ≤
    (encodePair (enc : Coded ei → List Bool) (encodePair (encodeList encodeBool) encodeBool)
      (x, (h, d))).length + 6 * (2 * ([] : List Bool).length + 1)
  simp only [encodePair_length, BooleanLists.length, encodeBool, List.length_cons, List.length_nil]
  omega
theorem fold_poly (hA : PolyTime (encStepIn ei) (encStepOut eq eo) A.next)
    (hf : PolyTime eq encBool f) :
    Poly (fun z : List Unit × (Coded ei × (List Bool × Bool)) =>
      z.1.foldl (fun b a => op ei A f (b, a)) z.2) :=
  ⟨PolyProgram.listFoldLinear (ea := (enc : Unit → List Bool))
    (eb := (enc : Coded ei × (List Bool × Bool) → List Bool)) (op_poly f hA hf).program () 6
    (fun b a => op_len f b a)⟩
theorem fold_eq (x : Coded ei) (n : ℕ) (t : List Bool × Bool) :
    (List.replicate n ()).foldl (fun b a => op ei A f (b, a)) (x, t) = (x, (stepFn A f x.val)^[n] t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldl_cons, Function.iterate_succ_apply]; exact ih _
theorem out_poly (hA : PolyTime (encStepIn ei) (encStepOut eq eo) A.next) :
    Poly (fun s : Coded ei × (List Bool × Bool) =>
      if s.2.2 then (⟨oOf default (A.next (s.1.val, s.2.1))⟩ : Coded eo) else ⟨default⟩) := by
  have hproj : Poly (fun s : Coded ei × (List Bool × Bool) => (s.1, s.2.1)) :=
    Poly.pair Poly.fst (Poly.comp Poly.fst Poly.snd)
  have hc : Poly (fun s : Coded ei × (List Bool × Bool) =>
      (⟨oOf default (A.next (s.1.val, s.2.1))⟩ : Coded eo)) := by
    apply coded_mk_poly
    refine of_eq (Automatic.Poly.ite (Poly.comp (isOut_poly hA) hproj)
      (Poly.comp Poly.list_tail (Poly.comp (word_poly hA) hproj)) (Automatic.Poly.const (eo default))) ?_
    intro s
    rcases A.next (s.1.val, s.2.1) with q | o <;> rfl
  exact Automatic.Poly.ite (Poly.comp Poly.snd Poly.snd) hc (Automatic.Poly.const _)
end Main
end ChvatalOneHard398.SAT.OracleLoop
open ChvatalOneHard398.SAT ChvatalOneHard398.SAT.OracleLoop OnlineCRS.Combine
  OAI.MetricKMedian.Binary.Automatic ChvatalOneHard398.SAT.Bridge in
theorem solution {I Q O : Type}
    (ei : I → List Sym) (eq : Q → List Sym) (eo : O → List Sym)
    (A : OracleAlg I Q O) (rounds : Polynomial ℕ) (f : Q → Bool) (default : O)
    (hA : PolyTime (encStepIn ei) (encStepOut eq eo) A.next)
    (hf : PolyTime eq encBool f) :
    PolyTime ei eo (fun x =>
      (oracleRun A f x (rounds.eval (ei x).length) []).output.getD default) := by
  apply polyTime_of_poly
  have hrep : Poly (fun x : Coded ei => List.replicate (rounds.eval (ei x.val).length) ()) :=
    rep_poly (L := fun x : Coded ei => (ei x.val).length) (rep_length_poly (coded_val_poly ei)) rounds
  have hin : Poly (fun x : Coded ei =>
      (List.replicate (rounds.eval (ei x.val).length) (), (x, (([] : List Bool), false)))) :=
    Poly.pair hrep (Poly.pair Poly.identity (OAI.MetricKMedian.Binary.Automatic.Poly.const _))
  have hfold := comp' (fold_poly f hA hf) hin (fun _ => rfl)
  refine comp' (out_poly default hA) hfold ?_
  intro x
  dsimp only
  rw [fold_eq, run_eq]
  dsimp only
  split <;> rfl
