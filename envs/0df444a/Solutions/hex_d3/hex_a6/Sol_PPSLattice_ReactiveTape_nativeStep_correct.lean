-- Prove2me | solution 1 for PPSLattice.ReactiveTape.nativeStep_correct
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T00:52:06.196944+00:00
-- url     : https://prove2.me/submissions/9001d0e1-e0e5-4c76-92ae-971880c5b7d8

import Definitions.hex_b6.hex_8a.Def_PPSLattice_NativeReactivePPS
import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits

set_option autoImplicit false
set_option maxHeartbeats 3000000
open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial
open scoped ENNReal BigOperators
namespace PPSLattice.EventApprox

theorem refl {α : Type} (p : PMF α) (ε : ℝ≥0∞) : EventApprox p p ε :=
  fun _ => ⟨le_self_add,le_self_add⟩
theorem map {α β : Type} {p q : PMF α} {ε : ℝ≥0∞} (h : EventApprox p q ε)
    (f : α → β) : EventApprox (p.map f) (q.map f) ε := by
  intro S
  simpa only [PMF.toOuterMeasure_map_apply] using h (f ⁻¹' S)
private theorem pmf_event_finite {α : Type} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S ≠ ⊤ := by
  rw [PMF.toOuterMeasure_apply]
  exact p.tsum_coe_indicator_ne_top S
private theorem positive_mass_le {α : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε) :
    (∑' x, (p x-q x)) ≤ ε := by
  classical
  let A : Set α := {x | q x < p x}
  have he : q.toOuterMeasure A + (∑' x, (p x-q x)) = p.toOuterMeasure A := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    apply tsum_congr
    intro x
    by_cases hx : q x < p x
    · simp [A, hx, add_comm (q x), tsub_add_cancel_of_le hx.le]
    · have hle : p x ≤ q x := le_of_not_gt hx
      simp [A, hx, tsub_eq_zero_of_le hle]
  exact (ENNReal.add_le_add_iff_left (pmf_event_finite q A)).1 (by rw [he]; exact h A)

private theorem bind_input_le {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε)
    (k : α → PMF β) (S : Set β) :
    (p.bind k).toOuterMeasure S ≤ (q.bind k).toOuterMeasure S + ε := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, (q x + (p x-q x)) * (k x).toOuterMeasure S := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact le_add_tsub
    _ = (∑' x, q x * (k x).toOuterMeasure S) + (∑' x, (p x-q x) * (k x).toOuterMeasure S) := by
      simp_rw [add_mul, ENNReal.tsum_add]
    _ ≤ _ := by
      refine add_le_add le_rfl ((ENNReal.tsum_le_tsum ?_).trans (positive_mass_le h))
      intro x
      calc
        _ ≤ (p x-q x) * (k x).toOuterMeasure Set.univ := by
          gcongr
          exact Set.subset_univ S
        _ = p x - q x := by
          rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _), mul_one]

/-- Applying the same randomized kernel to two laws cannot increase their
additive event error. -/
theorem bind_input {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (k : α → PMF β) :
    EventApprox (p.bind k) (q.bind k) ε :=
  fun S => ⟨bind_input_le (fun T => (h T).1) k S,bind_input_le (fun T => (h T).2) k S⟩

private theorem bind_kernel_le {α β : Type} (p : PMF α) (f g : α → PMF β) (ε : ℝ≥0∞)
    (h : ∀ x S, (f x).toOuterMeasure S ≤ (g x).toOuterMeasure S + ε) (S : Set β) :
    (p.bind f).toOuterMeasure S ≤ (p.bind g).toOuterMeasure S + ε := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, p x * ((g x).toOuterMeasure S + ε) := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact h x S
    _ = _ := by simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- A uniform error bound on each conditional kernel also bounds the error
after averaging over its initial state. -/
theorem bind_kernel {α β : Type} (p : PMF α) {f g : α → PMF β} {ε : ℝ≥0∞}
    (h : ∀ x, EventApprox (f x) (g x) ε) :
    EventApprox (p.bind f) (p.bind g) ε :=
  fun S => ⟨bind_kernel_le p f g ε (fun x T => (h x T).1) S,
    bind_kernel_le p g f ε (fun x T => (h x T).2) S⟩

end PPSLattice.EventApprox

set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary

namespace BeyondDS
namespace ExactTupleProgram

private def stageField (w : Str) : Str := w.flatMap (fun b => [true, b])
private def stageTuple (ws : List Str) : Str := ws.flatMap (fun w => stageField w ++ [false, false])

private def stage : Transducer where
  Q := Option Bool
  initial := none
  next s b := match s with
    | none => (some b, [])
    | some a => if a = b then (none, [true, b]) else if b then (none, [false, false]) else (none, [])
  finish _ := []

private def unfinished (cur : Str) : Str → Str
  | a :: b :: rest =>
    if a = b then unfinished (b :: cur) rest else if b then unfinished [] rest else unfinished cur rest
  | _ => cur.reverse

private theorem stage_run (cur w : Str) :
    stageField cur.reverse ++ stage.run none w =
      stageTuple (untupAux cur w) ++ stageField (unfinished cur w) := by
  match w with
  | [] => simp [stage, stageTuple, Transducer.run, untupAux, unfinished]
  | [a] => simp [stage, stageTuple, Transducer.run, untupAux, unfinished]
  | a :: b :: rest =>
    cases a <;> cases b
    · simpa [stage, stageField, Transducer.run, untupAux, unfinished, List.reverse_cons,
        List.flatMap_append, List.append_assoc] using stage_run (false :: cur) rest
    · have h := stage_run [] rest
      simp [stage, Transducer.run, untupAux, unfinished, stageTuple, List.append_assoc]
      simpa [stageField, stage, stageTuple] using h
    · simpa [stage, Transducer.run, untupAux, unfinished] using stage_run cur rest
    · simpa [stage, stageField, Transducer.run, untupAux, unfinished, List.reverse_cons,
        List.flatMap_append, List.append_assoc] using stage_run (true :: cur) rest
termination_by w.length

private def trim : Transducer where
  Q := Option (Option Bool)
  initial := some none
  next s b := match s with
    | none => (none, [b])
    | some none => (some (some b), [])
    | some (some a) => if b then (some none, []) else (none, [a, b])
  finish _ := []

private theorem trim_copy (w : Str) : trim.run none w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (b :: ·) ih

private theorem trim_discard_field (w rest : Str) :
    trim.run (some none) ((stageField w).reverse ++ rest) = trim.run (some none) rest := by
  induction w generalizing rest with
  | nil => rfl
  | cons b w ih =>
    simp only [stageField, List.flatMap_cons, List.reverse_append, List.append_assoc] at ih ⊢
    rw [ih]
    rfl

private theorem trim_stageTuple (ws : List Str) :
    trim.run (some none) (stageTuple ws).reverse = (stageTuple ws).reverse := by
  induction ws using List.reverseRecOn with
  | nil => rfl
  | append_singleton ws w _ =>
    simp only [stageTuple, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.reverse_append, List.append_assoc]
    change trim.run (some none) (false :: false :: _) = _
    change false :: false :: trim.run none _ = _
    rw [trim_copy]
    rfl

private def outputFields : Transducer where
  Q := Option Bool
  initial := none
  next s b := match s with
    | none => (some b, [])
    | some a => (none, if a then [true, b] else [false])
  finish _ := []

private theorem outputFields_stage (w rest : Str) :
    outputFields.run none (stageField w ++ [false, false] ++ rest) = quote w ++ outputFields.run none rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change true :: b :: outputFields.run none (stageField w ++ [false, false] ++ rest) = _
    rw [ih]
    rfl

private theorem outputFields_tuple (ws : List Str) :
    outputFields.run none (stageTuple ws) = encodeList id ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change outputFields.run none ((stageField w ++ [false,false]) ++ stageTuple ws) = _
    rw [outputFields_stage, ih]
    rfl

/-- A concrete finite-stack program implementing the published tuple parser on every raw word. -/
noncomputable def program : PolyProgram id (encodeList id) untup :=
  ((((stage.program.comp PolyProgram.reverse).comp trim.program).comp PolyProgram.reverse).comp
    outputFields.program).of_word (fun w => by
      have hs := stage_run [] w
      simp only [List.reverse_nil, stageField, List.flatMap_nil, List.nil_append] at hs
      change outputFields.run none
        (trim.run (some none) (stage.run none w).reverse).reverse = _
      rw [show stage.run none w = stageTuple (untup w) ++ stageField (unfinished [] w) from hs]
      rw [List.reverse_append, trim_discard_field, trim_stageTuple, List.reverse_reverse,
        outputFields_tuple])

end ExactTupleProgram

/-- The exact tuple parser in the published binary-machine list representation. -/
noncomputable def untupPolyProgram : PolyProgram id (encodeList id) untup :=
  ExactTupleProgram.program

end BeyondDS


set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace BeyondDS

private def tupleEncodeTransducer : Transducer where
  Q := Bool
  initial := false
  next pending b := if pending then (false, [b,b]) else if b then (true, []) else (false,[false,true])
  finish _ := []

private theorem run_tupleEncode_quote (w rest : Str) :
    tupleEncodeTransducer.run false (quote w ++ rest) =
      selfDelim w ++ tupleEncodeTransducer.run false rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change [b,b] ++ tupleEncodeTransducer.run false (quote w ++ rest) = _
    rw [ih]
    rfl

private theorem run_tupleEncode (ws : List Str) :
    tupleEncodeTransducer.run false (encodeList id ws) = tup ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change tupleEncodeTransducer.run false (quote w ++ encodeList id ws) = _
    exact (run_tupleEncode_quote w _).trans (congrArg (selfDelim w ++ ·) ih)

/-- The stock binary-machine encoder for the published tuple encoding. -/
noncomputable def tupPolyProgram : PolyProgram (encodeList id) id tup :=
  tupleEncodeTransducer.program.recode (encodeList id) (fun _ => rfl) run_tupleEncode

/-- The published tuple parser in the stock element-wise Boolean list encoding. -/
noncomputable def untupPolyProgramPacked : PolyProgram id
    (encodeList (encodeList encodeBool)) untup :=
  (untupPolyProgram.comp (BooleanLists.packProgram.listMap [])).congr _ (fun w => List.map_id (untup w))

/-- Serialize a tuple held in the stock element-wise Boolean list encoding. -/
noncomputable def tupPolyProgramPacked : PolyProgram (encodeList (encodeList encodeBool)) id tup :=
  ((BooleanLists.unpackProgram.listMap []).comp tupPolyProgram).congr _ (fun w => by simp)

end BeyondDS
namespace BeyondDS

private theorem untupAux_selfDelim (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons a w ih =>
    change untupAux cur (a :: a :: (selfDelim w ++ rest)) = _
    rw [untupAux, if_pos rfl, ih]
    simp [List.reverse_cons, List.append_assoc]

/-- The exact tuple parser left-inverts serialization on every tuple. -/
theorem tuple_leftInverse : Function.LeftInverse untup tup := by
  intro ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change untupAux [] (selfDelim w ++ tup ws) = _
    rw [untupAux_selfDelim]
    exact congrArg (w :: ·) ih

end BeyondDS
namespace PPSLattice

theorem clog_two_eq_size_pred (q : ℕ) : Nat.clog 2 q = (q - 1).size := by
  by_cases hq : q = 0
  · simp [hq]
  · apply le_antisymm
    · apply (Nat.clog_le_iff_le_pow (by decide)).mpr
      have h := Nat.lt_size_self (q - 1)
      omega
    · apply Nat.size_le.mpr
      have h := Nat.le_pow_clog (show 1 < 2 by decide) q
      omega

theorem poly_binaryDigits : Poly (Nat.bits : ℕ → List Bool) :=
  ⟨PolyProgram.natAsList⟩

theorem poly_wordValue : Poly (Word.value : List Bool → ℕ) :=
  ⟨BooleanLists.valueProgram⟩
theorem encNatLength_poly : Poly (fun xs : Str => encNat xs.length) := by
  have hm : Poly (fun xs : Str => xs.map fun _ => true) :=
    Poly.list_map (Automatic.Poly.const (α:=Str × Bool) true) Poly.identity
  have h := Poly.comp (f := fun p : Str × Str => p.1 ++ p.2) Poly.list_append
    (Poly.pair hm (Automatic.Poly.const ([false] : Str)))
  exact ⟨h.program.congr _ (by
    intro xs
    simp [encNat, List.map_const'])⟩

theorem takeBits_poly {α : Type} [Coding α] {f : α → Str} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => (f a).take (g a)) :=
  Poly.comp (f := fun p : Str × ℕ => p.1.take p.2)
    (show Poly (fun p : Str × ℕ => p.1.take p.2) from ⟨PolyProgram.listTake encodeBool false⟩)
    (Poly.pair hf hg)

theorem dropBits_poly {α : Type} [Coding α] {f : α → Str} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => (f a).drop (g a)) :=
  Poly.comp (f := fun p : Str × ℕ => p.1.drop p.2)
    (show Poly (fun p : Str × ℕ => p.1.drop p.2) from ⟨PolyProgram.listDrop encodeBool false⟩)
    (Poly.pair hf hg)

theorem tupleBits_poly : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

theorem untupleBits_poly : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩
private theorem poly_nat_pow {α : Type} [Coding α] {f : α → ℕ} (hf : Poly f) (n : ℕ) :
    Poly (fun a => (f a)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using Automatic.Poly.const (α:=α) (1:ℕ)
  | succ n ih =>
    simp only [pow_succ]
    exact Poly.comp (f := fun p : ℕ × ℕ => p.1 * p.2) Poly.nat_mul (Poly.pair ih hf)

theorem poly_eval_polynomial (p : Polynomial ℕ) : Poly p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Poly.comp (f := fun p : ℕ × ℕ => p.1 + p.2) Poly.nat_add (Poly.pair hp hq)
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Poly.comp (f := fun p : ℕ × ℕ => p.1 * p.2) Poly.nat_mul
      (Poly.pair (Automatic.Poly.const (c : ℕ)) (poly_nat_pow Poly.identity n))
theorem decBin_eq_wordValue (w : Str) : decBin w = Word.value w := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    change Nat.bit a (decBin as) = a.toNat+2*Word.value as
    rw [ih]
    cases a <;> simp [Nat.bit, Nat.add_comm]
private theorem map_apply_at_of_injective {α β : Type} (f : α → β) (p : PMF α)
    (h : Function.Injective f) (a : α) :
    (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    exact if_neg (fun he => hb (h he).symm)

theorem map_uniformOfFintype_equiv {α β : Type}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [map_apply_at_of_injective _ _ e.injective,
    PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_congr e]

theorem iidVec_uniformOfFintype {α : Type} [Fintype α] [Nonempty α] (n : ℕ) :
    iidVec (PMF.uniformOfFintype α) n = PMF.uniformOfFintype (Fin n → α) := by
  classical
  induction n with
  | zero =>
    ext w
    simp [iidVec, PMF.pure_apply, PMF.uniformOfFintype_apply, Subsingleton.elim w Fin.elim0]
  | succ n ih =>
    ext w
    rw [iidVec, PMF.bind_apply, tsum_eq_single (w 0)]
    · have hc : Function.Injective (Fin.cons (α := fun _ : Fin (n+1) => α) (w 0) : (Fin n → α) → Fin (n+1) → α) := by
        intro a b h
        simpa only [Fin.tail_cons] using congrArg Fin.tail h
      have hm :
          ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons (w 0))) w =
            iidVec (PMF.uniformOfFintype α) n (Fin.tail w) := by
        conv_lhs => rw [← Fin.cons_self_tail w]
        exact map_apply_at_of_injective _ _ hc _
      rw [hm, ih, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
        PMF.uniformOfFintype_apply]
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, pow_succ]
      simp only [Nat.cast_mul, Nat.cast_pow]
      rw [ENNReal.mul_inv] <;> simp [mul_comm]
    · intro a ha
      have hz : ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons a)) w = 0 := by
        apply (PMF.apply_eq_zero_iff _ _).mpr
        intro hw
        obtain ⟨v, _, hv⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
        apply ha
        simpa only [Fin.cons_zero] using congrFun hv 0
      rw [hz, mul_zero]
theorem uniformDist_support_length (n : ℕ) {xs : Str} (hx : xs ∈ (AvgPHETH.uniformDist n).support) :
    xs.length = n := by
  obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  simp

theorem uniformDist_zero : AvgPHETH.uniformDist 0 = PMF.pure [] := by
  unfold AvgPHETH.uniformDist
  rw [← iidVec_uniformOfFintype, iidVec, PMF.pure_map]
  rfl

theorem uniformDist_succ (n : ℕ) :
    AvgPHETH.uniformDist (n+1) =
      (PMF.uniformOfFintype Bool).bind fun b => (AvgPHETH.uniformDist n).map (List.cons b) := by
  unfold AvgPHETH.uniformDist
  rw [← iidVec_uniformOfFintype (α:=Bool) (n+1), iidVec, PMF.map_bind]
  congr 1
  funext b
  rw [PMF.map_comp, PMF.map_comp, iidVec_uniformOfFintype]
  congr 1
  funext v
  simp [List.ofFn_succ]

/-- Concatenation of independent fair tapes is uniform on the sum of their lengths. -/
theorem uniformDist_append (m n : ℕ) :
    (AvgPHETH.uniformDist m).bind (fun a => (AvgPHETH.uniformDist n).map (a ++ ·)) =
      AvgPHETH.uniformDist (m+n) := by
  induction m with
  | zero =>
    simp only [uniformDist_zero, Nat.zero_add, PMF.pure_bind, List.nil_append]
    exact PMF.map_id _
  | succ m ih =>
    rw [uniformDist_succ, PMF.bind_bind, Nat.succ_add, uniformDist_succ]
    congr 1
    funext c
    rw [PMF.bind_map, ← ih, PMF.map_bind]
    congr 1
    funext xs
    rw [PMF.map_comp]
    rfl

/-- Taking a prefix of a longer fair tape gives exactly the shorter fair-tape law. -/
theorem uniformDist_take (m n : ℕ) (hm : m ≤ n) :
    (AvgPHETH.uniformDist n).map (List.take m) = AvgPHETH.uniformDist m := by
  induction m generalizing n with
  | zero =>
    change (AvgPHETH.uniformDist n).map (Function.const Str []) = AvgPHETH.uniformDist 0
    rw [PMF.map_const, uniformDist_zero]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [uniformDist_succ, uniformDist_succ, PMF.map_bind]
      congr 1
      funext b
      rw [PMF.map_comp, ← ih n (by omega), PMF.map_comp]
      rfl
theorem reactiveStep_uniform (D : RestrictedDec.Adversary) (lam r : ℕ)
    (state input : Str) (hr : D.p.eval lam ≤ r) :
    (AvgPHETH.uniformDist r).map (reactiveStep D lam state input) = D.activate lam state input := by
  let cap := D.p.eval lam
  let run : Str → Str × Str := fun tape =>
    let out := BeyondDS.untup (D.f (BeyondDS.tup [encNat lam,state,input,tape]))
    ((out.getD 0 []).take cap,(out.getD 1 []).take cap)
  change (AvgPHETH.uniformDist r).map (run ∘ List.take cap) = _
  rw [← PMF.map_comp, uniformDist_take _ _ hr]
  unfold AvgPHETH.uniformDist RestrictedDec.Adversary.activate
  rw [PMF.map_comp]
  rfl

/-- Compile a reactive step with an explicit unary clock and arbitrary state. -/
theorem reactiveStep_poly (D : RestrictedDec.Adversary) (hD : Poly D.f) :
    Poly (fun a : Str × Str × Str × Str => reactiveStep D a.1.length a.2.1 a.2.2.1 a.2.2.2) := by
  let Budget : (Str × Str × Str × Str) → ℕ := fun a => D.p.eval a.1.length
  have hBudget : Poly Budget := Poly.comp (f := D.p.eval) (poly_eval_polynomial D.p) (by fun_prop)
  have hClock := Poly.comp (f := fun w : Str => encNat w.length) encNatLength_poly
    (Poly.fst (α:=Str) (β:=Str×Str×Str))
  have hTape := takeBits_poly (show Poly (fun a : Str × Str × Str × Str => a.2.2.2) by fun_prop) hBudget
  have hArgs : Poly (fun a : Str × Str × Str × Str =>
      [encNat a.1.length,a.2.1,a.2.2.1,a.2.2.2.take (Budget a)]) := by
    exact Poly.comp (f := fun a : Str × Str × Str × Str => [a.1,a.2.1,a.2.2.1,a.2.2.2])
      (by fun_prop) (Poly.pair hClock (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) hTape)))
  have hResult := Poly.comp (f := BeyondDS.untup) untupleBits_poly
    (Poly.comp (f:=D.f) hD (Poly.comp (f := BeyondDS.tup) tupleBits_poly hArgs))
  exact Poly.pair
    (takeBits_poly (Poly.list_getD_comp [] hResult (Automatic.Poly.const 0)) hBudget)
    (takeBits_poly (Poly.list_getD_comp [] hResult (Automatic.Poly.const 1)) hBudget)

end PPSLattice
namespace PPSLattice.ReactiveTape

@[local fun_prop] theorem nativeField_poly (i : ℕ) : Poly (nativeField i) :=
  Poly.list_getD_comp [] untupleBits_poly (Automatic.Poly.const i)

@[local fun_prop] theorem nativeBits_poly : Poly decBin :=
  ⟨poly_wordValue.program.congr _ (fun w => (decBin_eq_wordValue w).symm)⟩

@[local fun_prop] theorem nativeGetD_poly (i : ℕ) : Poly (fun w : Str => w.getD i false) :=
  Poly.list_getD_comp false Poly.identity (Automatic.Poly.const i)
@[local fun_prop] theorem nativeTag_poly (b : Bool) : Poly (nativeTag b) := by
  have h : Poly (fun w : Str => decide (w.getD 1 false = b)) := by
    cases b with
    | false =>
      refine ⟨(Poly.comp Poly.bool_not (nativeGetD_poly 1)).program.congr _ ?_⟩
      intro w
      cases w.getD 1 false <;> rfl
    | true =>
      refine ⟨(nativeGetD_poly 1).program.congr _ ?_⟩
      intro w
      cases w.getD 1 false <;> rfl
  unfold nativeTag
  fun_prop

theorem nativeTag_iff (b : Bool) (w : Str) : nativeTag b w = true ↔ w = [false,b] := by
  cases w with
  | nil => simp [nativeTag]
  | cons a w =>
    cases w with
    | nil => simp [nativeTag]
    | cons c tail =>
      cases a <;> cases c <;> cases b <;> cases tail <;> simp [nativeTag]
@[local fun_prop] theorem validNativeQuery_poly : Poly validNativeQuery := by
  have h : Poly (fun p : ℕ × ℕ × ℕ × Str × ℕ =>
      decide (1 ≤ p.2.2.1) && decide (p.2.2.1 ≤ p.1) &&
        !(decide (p.2.2.1 = p.2.1)) && decide (p.2.2.2.1.length = p.2.2.2.2)) := by
    fun_prop
  exact ⟨h.program.congr _ (fun p => by simp [validNativeQuery,Finset.mem_Icc,Bool.and_assoc])⟩
@[local fun_prop] theorem validNativeSet_poly : Poly validNativeSet := by
  have hS : Poly (fun p : NativeSetInput => BeyondDS.untup p.2.2.2) :=
    Poly.comp untupleBits_poly (by fun_prop)
  have hB : Poly (fun p : NativeSetInput × Str => nativeSetBad p.1.1 p.2) := by
    unfold nativeSetBad
    fun_prop
  have hM : Poly (fun p : NativeSetInput × Str => nativeSetMatches p.1.2.1 p.2) := by
    unfold nativeSetMatches
    fun_prop
  have hRange : Poly (fun p : NativeSetInput => ((BeyondDS.untup p.2.2.2).filter (nativeSetBad p.1)).isEmpty) :=
    Poly.comp Poly.list_empty (Poly.list_filter hB hS)
  have hChoose : Poly (fun p : NativeSetInput => !((BeyondDS.untup p.2.2.2).filter (nativeSetMatches p.2.1)).isEmpty) :=
    Poly.comp Poly.bool_not (Poly.comp Poly.list_empty (Poly.list_filter hM hS))
  have hIf : Poly (fun p : NativeSetInput => if p.2.2.1 then
      !(!((BeyondDS.untup p.2.2.2).filter (nativeSetMatches p.2.1)).isEmpty)
    else !((BeyondDS.untup p.2.2.2).filter (nativeSetMatches p.2.1)).isEmpty) :=
    Poly.ite_prop (by simpa using (show Poly (fun p : NativeSetInput => p.2.2.1) by fun_prop))
      (Poly.comp Poly.bool_not hChoose) hChoose
  exact Poly.comp (f := fun p : Bool × Bool => p.1 && p.2) Poly.bool_and (Poly.pair hRange hIf)

private theorem filter_empty_iff {α : Type} (p : α → Bool) (L : List α) :
    (L.filter p).isEmpty = true ↔ ∀ x ∈ L, p x = false := by
  induction L with
  | nil => simp
  | cons a L ih => cases h : p a <;> simp [h,ih]

private theorem filter_nonempty_iff {α : Type} (p : α → Bool) (L : List α) :
    (!(L.filter p).isEmpty) = true ↔ ∃ x ∈ L, p x = true := by
  induction L with
  | nil => simp
  | cons a L ih => cases h : p a <;> simp [h,ih]

theorem validNativeSet_iff (N istar : ℕ) (payload : Bool) (w : Str) :
    validNativeSet (N,istar,payload,w) = true ↔
      decSet w ⊆ Finset.Icc 1 N ∧
        ((payload = true ∧ istar ∉ decSet w) ∨ (payload = false ∧ istar ∈ decSet w)) := by
  have hRange : ((BeyondDS.untup w).filter (nativeSetBad N)).isEmpty = true ↔
      decSet w ⊆ Finset.Icc 1 N := by
    rw [filter_empty_iff]
    simp [nativeSetBad,decSet,Finset.subset_iff,Finset.mem_Icc,List.mem_map]
  have hChoose : (!((BeyondDS.untup w).filter (nativeSetMatches istar)).isEmpty) = true ↔
      istar ∈ decSet w := by
    rw [filter_nonempty_iff]
    simp [nativeSetMatches,decSet,List.mem_map]
  change (((BeyondDS.untup w).filter (nativeSetBad N)).isEmpty &&
    (if payload then !(!((BeyondDS.untup w).filter (nativeSetMatches istar)).isEmpty)
     else !((BeyondDS.untup w).filter (nativeSetMatches istar)).isEmpty)) = true ↔ _
  rw [Bool.and_eq_true,hRange]
  cases payload
  · simpa only [Bool.false_eq_true,if_false,false_and,true_and,false_or] using
      (and_congr_right (fun _ => hChoose) :
        (_ ∧ (!((BeyondDS.untup w).filter (nativeSetMatches istar)).isEmpty) = true) ↔
          (_ ∧ istar ∈ decSet w))
  · simp only [if_true,Bool.true_eq,Bool.false_eq_true,true_and]
    rw [← hChoose]
    cases ((BeyondDS.untup w).filter (nativeSetMatches istar)).isEmpty <;> simp
private theorem nativeBoolIte {α β : Type} [Coding α] [Coding β]
    {test : α → Bool} {f g : α → β} (ht : Poly test) (hf : Poly f) (hg : Poly g) :
    Poly (fun x => if test x then f x else g x) :=
  Poly.ite_prop (show Poly (fun x => decide (test x = true)) by simpa using ht) hf hg
theorem nativeAfter_poly (A : RestrictedDec.Adversary) (hA : Poly A.f)
    (sampleEnc : NativeEnc) (hEnc : Poly sampleEnc) (sampleKey : NativeKey) (hKey : Poly sampleKey)
    (reject : NativeReject) (hReject : Poly reject) :
    Poly (nativeAfter A sampleEnc sampleKey reject) := by
  have hFrame : Poly (fun p : ℕ × Str × Str => ppsFrame p.1 p.2.1 p.2.2) := by
    exact Poly.comp tupleBits_poly
      (Poly.comp (f := fun p : Str × Str × Str => [p.1,p.2.1,p.2.2]) (by fun_prop)
        (Poly.pair (Poly.comp poly_binaryDigits Poly.fst) Poly.snd))
  let clock (p : NativeAfterInput) := p.1
  let N (p : NativeAfterInput) := p.2.1
  let istar (p : NativeAfterInput) := p.2.2.1
  let payload (p : NativeAfterInput) := p.2.2.2.1
  let ctx (p : NativeAfterInput) := p.2.2.2.2.1
  let remaining (p : NativeAfterInput) := p.2.2.2.2.2.1
  let r (p : NativeAfterInput) := p.2.2.2.2.2.2.1
  let aux (p : NativeAfterInput) := p.2.2.2.2.2.2.2.1
  let last (p : NativeAfterInput) := p.2.2.2.2.2.2.2.2.1
  let fair (p : NativeAfterInput) := p.2.2.2.2.2.2.2.2.2
  let tag (p : NativeAfterInput) := nativeField 0 (r p).2
  let arg (p : NativeAfterInput) := nativeField 1 (r p).2
  let mu (p : NativeAfterInput) := nativeField 2 (r p).2
  let ct (p : NativeAfterInput) := sampleEnc (ctx p,decBin (arg p),mu p,aux p)
  let sk (p : NativeAfterInput) := sampleKey (ctx p,arg p,aux p)
  have hTag (b : Bool) : Poly (fun p : NativeAfterInput => nativeTag b (tag p)) := by
    dsimp [tag,r]
    fun_prop
  have hQuery : Poly (fun p : NativeAfterInput =>
      validNativeQuery (N p,istar p,decBin (arg p),mu p,(clock p).length)) := by
    dsimp [N,istar,arg,r,mu,clock]
    fun_prop
  have hSet : Poly (fun p : NativeAfterInput =>
      nativeTag true (tag p) && validNativeSet (N p,istar p,payload p,arg p) && decide (0 < remaining p)) := by
    dsimp [tag,N,istar,payload,arg,r,remaining]
    fun_prop
  have hCt : Poly ct := Poly.comp (f:=sampleEnc) hEnc (by dsimp [ctx,arg,mu,aux,r]; fun_prop)
  have hSk : Poly sk := Poly.comp (f:=sampleKey) hKey (by dsimp [ctx,arg,aux,r]; fun_prop)
  have hStop : Poly (fun p : NativeAfterInput => reject (ctx p,ct p)) :=
    Poly.comp (f:=reject) hReject (Poly.pair (by change Poly (fun p : NativeAfterInput => p.2.2.2.2.1); fun_prop) hCt)
  have hCont {input : NativeAfterInput → Str} (hInput : Poly input) :
      Poly (fun p : NativeAfterInput => (false,false,ppsFrame (remaining p) (r p).1 (input p))) :=
    Poly.pair (Automatic.Poly.const false) (Poly.pair (Automatic.Poly.const false)
      (Poly.comp (f:=fun p : ℕ × Str × Str => ppsFrame p.1 p.2.1 p.2.2) hFrame
        (Poly.pair (by change Poly (fun p : NativeAfterInput => p.2.2.2.2.2.1); fun_prop) (Poly.pair (by change Poly (fun p : NativeAfterInput => p.2.2.2.2.2.2.1.1); fun_prop) hInput))))
  have hFail : Poly (fun p : NativeAfterInput => ((true,fair p,[]) : Frame)) := by
    dsimp [fair]
    fun_prop
  have hDone := Automatic.Poly.const (α:=NativeAfterInput) ((true,false,[]) : Frame)
  have hEncBranch : Poly (fun p : NativeAfterInput =>
      if reject (ctx p,ct p) then (true,false,[]) else (false,false,ppsFrame (remaining p) (r p).1 (ct p))) :=
    nativeBoolIte hStop hDone (hCont hCt)
  have hQueryBranch := nativeBoolIte hQuery hEncBranch (hCont (Automatic.Poly.const ([] : Str)))
  let terminal (p : NativeAfterInput) := reactiveStep A (clock p).length (r p).1 (sk p) (last p)
  have hTerminal : Poly terminal := Poly.comp (reactiveStep_poly A hA)
    (Poly.pair (by exact Poly.fst) (Poly.pair (by change Poly (fun p : NativeAfterInput => p.2.2.2.2.2.2.1.1); fun_prop)
      (Poly.pair hSk (by change Poly (fun p : NativeAfterInput => p.2.2.2.2.2.2.2.2.1); fun_prop))))
  have hFinal (i : ℕ) : Poly (fun p : NativeAfterInput => nativeField i (terminal p).2) :=
    Poly.comp (nativeField_poly i) (Poly.comp Poly.snd hTerminal)
  have hFinalTag (b : Bool) := Poly.comp (nativeTag_poly b) (hFinal 0)
  have hIsMove := Poly.comp Poly.bool_or (Poly.pair (hFinalTag false) (hFinalTag true))
  have hFinalBit := Poly.comp (nativeGetD_poly 0) (hFinal 1)
  have hGuess : Poly (fun p : NativeAfterInput => ((true,(nativeField 1 (terminal p).2).getD 0 false,[]) : Frame)) :=
    Poly.pair (Automatic.Poly.const true) (Poly.pair hFinalBit (Automatic.Poly.const ([] : Str)))
  have hTerminalBranch := nativeBoolIte hIsMove hFail hGuess
  exact nativeBoolIte (hTag false) hQueryBranch
    (nativeBoolIte hSet hTerminalBranch hFail)
theorem nativeStep_poly (A : RestrictedDec.Adversary) (hA : Poly A.f) (sampleEnc : NativeEnc)
    (hEnc : Poly sampleEnc) (sampleKey : NativeKey) (hKey : Poly sampleKey) (reject : NativeReject)
    (hReject : Poly reject) : Poly (nativeStep A sampleEnc sampleKey reject) := by
  apply Poly.comp (f := nativeAfter A sampleEnc sampleKey reject)
    (nativeAfter_poly A hA sampleEnc hEnc sampleKey hKey reject hReject)
  let field (i : ℕ) (p : Str × Str × Str) := nativeField i p.1
  let ff (i : ℕ) (p : Str × Str × Str) := nativeField i p.2.1
  let clock (p : Str × Str × Str) := field 0 p
  let n (p : Str × Str × Str) := A.p.eval (clock p).length
  let a (p : Str × Str × Str) := (field 4 p).length
  have hField (i : ℕ) : Poly (field i) := Poly.comp (nativeField_poly i) Poly.fst
  have hFrameField (i : ℕ) : Poly (ff i) := Poly.comp (nativeField_poly i) (by fun_prop)
  have hCount : Poly (fun p : Str × Str × Str => decBin (ff 0 p)-1) :=
    Poly.comp (f := fun v : ℕ => v-1) (by fun_prop) (Poly.comp nativeBits_poly (hFrameField 0))
  have hn : Poly n := Poly.comp (poly_eval_polynomial A.p) (Poly.comp Poly.list_length (hField 0))
  have ha : Poly a := Poly.comp Poly.list_length (hField 4)
  have hnA : Poly (fun p : Str × Str × Str => n p + a p) := Poly.comp Poly.nat_add (Poly.pair hn ha)
  have hT : Poly (fun p : Str × Str × Str => p.2.2) := by fun_prop
  have hFirst := Poly.comp (reactiveStep_poly A hA)
    (Poly.pair (hField 0) (Poly.pair (hFrameField 1) (Poly.pair (hFrameField 2) hT)))
  have hAux := takeBits_poly (dropBits_poly hT hn) ha
  have hLast := dropBits_poly hT hnA
  have hFair := Poly.list_getD_comp false hT (Poly.comp Poly.nat_add (Poly.pair hnA hn))
  have hCoins := Poly.pair hAux (Poly.pair hLast hFair)
  have hConv := Poly.pair (hField 5) (Poly.pair hCount (Poly.pair hFirst hCoins))
  have hBounds := Poly.pair (Poly.comp nativeBits_poly (hField 1))
    (Poly.pair (Poly.comp nativeBits_poly (hField 2))
      (Poly.pair (Poly.comp (nativeGetD_poly 0) (hField 3)) hConv))
  exact Poly.pair (hField 0) hBounds

end PPSLattice.ReactiveTape
namespace PPSLattice.ReactiveTape

private theorem bind_congr_support' {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h _ ha]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha,zero_mul,zero_mul]

private theorem uniformDist_one_eq :
    AvgPHETH.uniformDist 1 = (PMF.uniformOfFintype Bool).map (fun b => [b]) := by
  rw [show (1 : ℕ) = 0+1 by decide,uniformDist_succ,uniformDist_zero]
  simp only [PMF.pure_map]
  rfl

private theorem map_tape_four {α : Type} (f : Str → α) (n a : ℕ) :
    (AvgPHETH.uniformDist (n+a+n+1)).map f =
      (AvgPHETH.uniformDist n).bind fun u =>
        (AvgPHETH.uniformDist a).bind fun v =>
          (AvgPHETH.uniformDist n).bind fun w =>
            (PMF.uniformOfFintype Bool).map (fun b => f (u++v++w++[b])) := by
  rw [show n+a+n+1 = n+(a+(n+1)) by omega]
  symm
  simp_rw [List.append_assoc]
  rw [← uniformDist_append,PMF.map_bind]
  congr 1
  funext u
  rw [PMF.map_comp, ← uniformDist_append, PMF.map_bind]
  congr 1
  funext v
  rw [PMF.map_comp, ← uniformDist_append, PMF.map_bind]
  congr 1
  funext w
  rw [PMF.map_comp,uniformDist_one_eq,PMF.map_comp]
  rfl

private theorem decBin_encBin (n : ℕ) : decBin (encBin n) = n := by
  simp [decBin_eq_wordValue,encBin,Word.value_bits]

/-- The finite machine uses the original first activation and independent fresh
coins for the selected oracle response, last activation, and fair fallback. -/
theorem nativeStep_joint (A : RestrictedDec.Adversary) (sampleEnc : NativeEnc)
    (sampleKey : NativeKey) (reject : NativeReject)
    (clock : Str) (N istar : ℕ) (payload : Bool) (aux cap ctx : Str)
    (remaining : ℕ) (state input : Str) :
    let n := A.p.eval clock.length
    let cfg : Config := (nativeContext clock (encBin N) (encBin istar) [payload] aux ctx,
      cap,List.replicate (n+aux.length+n+1) false)
    compiledStepLaw (nativeStep A sampleEnc sampleKey reject) cfg (ppsFrame (remaining+1) state input) =
      (A.activate clock.length state input).bind fun r =>
        (AvgPHETH.uniformDist aux.length).bind fun v =>
          (AvgPHETH.uniformDist n).bind fun w =>
            (PMF.uniformOfFintype Bool).map (fun b =>
              observe cfg (nativeAfter A sampleEnc sampleKey reject
                (clock,N,istar,payload,ctx,remaining,r,v,w,b))) := by
  dsimp only
  unfold compiledStepLaw
  simp only [List.length_replicate]
  rw [map_tape_four, ← reactiveStep_uniform A clock.length (A.p.eval clock.length) state input le_rfl,
    PMF.bind_map]
  apply bind_congr_support'
  intro u hu
  have hU := PPSLattice.uniformDist_support_length _ hu
  apply bind_congr_support'
  intro v hv
  have hV := PPSLattice.uniformDist_support_length _ hv
  apply bind_congr_support'
  intro w hw
  have hW := PPSLattice.uniformDist_support_length _ hw
  congr 1
  funext b
  unfold nativeStep
  dsimp only
  have hCtx := BeyondDS.tuple_leftInverse [clock,encBin N,encBin istar,[payload],aux,ctx]
  have hFrame := BeyondDS.tuple_leftInverse [encBin (remaining+1),state,input]
  simp only [nativeField,nativeContext,ppsFrame,hCtx,hFrame,List.getD_cons_zero,List.getD_cons_succ,
    decBin_encBin, Nat.add_sub_cancel]
  have hUV : (u++v).length = A.p.eval clock.length+aux.length := by simp [hU,hV]
  have hUVW : (u++v++w).length = A.p.eval clock.length+aux.length+A.p.eval clock.length := by simp only [List.length_append,hU,hV,hW]
  have ht : (u++v++w++[b]).take (A.p.eval clock.length) = u := by
    simp only [List.append_assoc]
    rw [List.take_left' hU]
  have hx : ((u++v++w++[b]).drop (A.p.eval clock.length)).take aux.length = v := by
    simp only [List.append_assoc]
    rw [List.drop_left' hU,List.take_left' hV]
  have hy : (u++v++w++[b]).drop (A.p.eval clock.length+aux.length) = w++[b] := by
    rw [List.append_assoc (u++v),List.drop_left' hUV]
  have hz : (u++v++w++[b]).getD (A.p.eval clock.length+aux.length+A.p.eval clock.length) false = b := by
    rw [← hUVW,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega)]
    simp
  have hr : reactiveStep A clock.length state input (u++v++w++[b]) =
      reactiveStep A clock.length state input u := by
    unfold reactiveStep
    dsimp only
    have hTake : u.take (A.p.eval clock.length) = u := List.take_of_length_le hU.le
    rw [ht,hTake]
  -- Taking the budget prefix discards the final fair fallback bit.
  have hl (w0 sk : Str) : reactiveStep A clock.length w0 sk (w++[b]) =
      reactiveStep A clock.length w0 sk w := by
    unfold reactiveStep
    dsimp only
    have hTake : w.take (A.p.eval clock.length) = w := List.take_of_length_le hW.le
    rw [List.take_left' hW,hTake]
  rw [hx,hy,hz,hr]
  unfold nativeAfter nativeField
  dsimp only
  rw [hl]

end PPSLattice.ReactiveTape
namespace PPSLattice.ReactiveTape

private def unboundedObs (r : Frame) : Bool ⊕ Str :=
  if r.1 then .inl r.2.1 else .inr r.2.2

private theorem observe_eq_of_cap (cfg : Config) (r : Frame)
    (h : r.1 = false → r.2.2.length ≤ cfg.2.1.length) : observe cfg r = unboundedObs r := by
  unfold observe unboundedObs
  cases hb : r.1
  · simp [List.take_of_length_le (h hb)]
  · simp

private theorem bind_congr_on_support {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h _ ha]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha,zero_mul,zero_mul]

private theorem state_length_of_activate_support (A : RestrictedDec.Adversary) (lam : ℕ)
    (s i : Str) (r : Str × Str) (hr : r ∈ (A.activate lam s i).support) :
    r.1.length ≤ A.p.eval lam := by
  rw [← reactiveStep_uniform A lam (A.p.eval lam) s i le_rfl, PMF.mem_support_map_iff] at hr
  obtain ⟨d,_,rfl⟩ := hr
  exact List.length_take_le _ _

private theorem nativeAfter_length_bound (A : RestrictedDec.Adversary) (e : NativeEnc)
    (k : NativeKey) (j : NativeReject)
    (clock ctx cap : Str) (N istar rem : ℕ) (payload : Bool) (r : Str × Str)
    (v w : Str) (b : Bool)
    (hEmpty : (ppsFrame rem r.1 []).length ≤ cap.length)
    (hEnc : ∀ i mu, (ppsFrame rem r.1 (e (ctx,i,mu,v))).length ≤ cap.length) :
    let out := nativeAfter A e k j (clock,N,istar,payload,ctx,rem,r,v,w,b)
    out.1 = false → out.2.2.length ≤ cap.length := by
  unfold nativeAfter
  dsimp only
  split
  · split
    · split
      · simp
      · exact fun _ => hEnc _ _
    · exact fun _ => hEmpty
  · split
    · split <;> simp
    · simp

private theorem decPMove_ifs (o : Str) :
    decPMove o =
      if nativeTag false (nativeField 0 o) then
        .query (decBin (nativeField 1 o)) (nativeField 2 o)
      else if nativeTag true (nativeField 0 o) then .setS (decSet (nativeField 1 o))
      else .guess ((nativeField 1 o).getD 0 false) := by
  unfold decPMove nativeField
  dsimp only
  rw [List.headD_eq_getD]
  split
  · rename_i h; rw [h]; rfl
  · rename_i h; rw [h]; rfl
  · next hs ht =>
    have hs' : nativeTag false ((BeyondDS.untup o).getD 0 []) ≠ true := fun h =>
      hs ((nativeTag_iff false _).mp h)
    have ht' : nativeTag true ((BeyondDS.untup o).getD 0 []) ≠ true := fun h =>
      ht ((nativeTag_iff true _).mp h)
    rw [if_neg hs',if_neg ht']

private noncomputable def fairOutcome : PMF (Bool ⊕ Str) :=
  (PMF.uniformOfFintype Bool).map Sum.inl

private noncomputable def lastOutcome (w : Str) : PMF (Bool ⊕ Str) :=
  match decPMove w with
  | .guess b => PMF.pure (.inl b)
  | _ => fairOutcome

private theorem lastOutcome_explicit (w : Str) :
    lastOutcome w = (PMF.uniformOfFintype Bool).map (fun b =>
      if nativeTag false (nativeField 0 w) || nativeTag true (nativeField 0 w) then .inl b
      else .inl ((nativeField 1 w).getD 0 false)) := by
  unfold lastOutcome
  rw [decPMove_ifs]
  by_cases hQ : nativeTag false (nativeField 0 w) = true
  · simp [hQ,fairOutcome]
  by_cases hS : nativeTag true (nativeField 0 w) = true
  · simp [hQ,hS,fairOutcome]
  · have hQ' : nativeTag false (nativeField 0 w) = false := Bool.eq_false_of_not_eq_true hQ
    have hS' : nativeTag true (nativeField 0 w) = false := Bool.eq_false_of_not_eq_true hS
    simp only [hQ',hS',Bool.false_eq_true,if_false,Bool.false_or,PMF.map,Function.comp_def,PMF.bind_const]

private noncomputable def encOutcome (reject : Str → Bool) (rem : ℕ) (s : Str) (ct : Str) :
    Bool ⊕ Str := if reject ct then .inl false else .inr (ppsFrame rem s ct)

private noncomputable def conditionalOutcome (A : RestrictedDec.Adversary)
    (lam N istar rem : ℕ) (payload : Bool) (r : Str × Str)
    (encSource : ℕ → Str → PMF Str) (keySource : Str → PMF Str) (reject : Str → Bool) :
    PMF (Bool ⊕ Str) :=
  match decPMove r.2 with
  | .query i mu =>
    if i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam then
      (encSource i mu).map (encOutcome reject rem r.1)
    else PMF.pure (.inr (ppsFrame rem r.1 []))
  | .setS S =>
    if S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S)) then
      if rem = 0 then fairOutcome else
        (keySource (nativeField 1 r.2)).bind fun sk => (A.activate lam r.1 sk).bind (lastOutcome ∘ Prod.snd)
    else fairOutcome
  | .guess _ => fairOutcome

private theorem compiledConditional_eq (A : RestrictedDec.Adversary) (e : NativeEnc)
    (k : NativeKey) (j : NativeReject) (clock aux ctx : Str)
    (N istar rem : ℕ) (payload : Bool) (r : Str × Str) :
    ( (AvgPHETH.uniformDist aux.length).bind fun v =>
        (AvgPHETH.uniformDist (A.p.eval clock.length)).bind fun w =>
          (PMF.uniformOfFintype Bool).map (fun b =>
            unboundedObs (nativeAfter A e k j (clock,N,istar,payload,ctx,rem,r,v,w,b)))) =
      conditionalOutcome A clock.length N istar rem payload r
        (fun i mu => (AvgPHETH.uniformDist aux.length).map (fun v => e (ctx,i,mu,v)))
        (fun raw => (AvgPHETH.uniformDist aux.length).map (fun v => k (ctx,raw,v)))
        (fun ct => j (ctx,ct)) := by
  unfold conditionalOutcome
  rw [decPMove_ifs]
  let tag := nativeField 0 r.2
  let arg := nativeField 1 r.2
  let i := decBin arg
  let mu := nativeField 2 r.2
  by_cases hQ : nativeTag false tag = true
  · have hQ' : nativeTag false (nativeField 0 r.2) = true := hQ
    simp only [hQ',if_true]
    by_cases hv : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = clock.length
    · have hv' : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = clock.length := hv
      have hV : validNativeQuery (N,istar,i,mu,clock.length) = true := by
        simpa [validNativeQuery] using hv'
      rw [if_pos hv']
      unfold nativeAfter
      dsimp only
      simp only [show nativeTag false (nativeField 0 r.2) = true from hQ,
        show validNativeQuery (N,istar,decBin (nativeField 1 r.2),nativeField 2 r.2,clock.length) = true from hV,if_true]
      rw [PMF.map_comp]
      change _ = (AvgPHETH.uniformDist aux.length).bind (fun v => PMF.pure
        (encOutcome (fun ct => j (ctx,ct)) rem r.1 (e (ctx,i,mu,v))))
      apply congrArg (PMF.bind (AvgPHETH.uniformDist aux.length))
      funext v
      rw [PMF.bind_const]
      change (PMF.uniformOfFintype Bool).map (fun _ =>
        unboundedObs (if j (ctx,e (ctx,i,mu,v)) then (true,false,[])
          else (false,false,ppsFrame rem r.1 (e (ctx,i,mu,v))))) = _
      cases hJ : j (ctx,e (ctx,i,mu,v)) <;>
        simp only [hJ,unboundedObs,encOutcome,Bool.false_eq_true,if_false,if_true,PMF.map,Function.comp_def,PMF.bind_const]
    · have hV : validNativeQuery (N,istar,i,mu,clock.length) = false := by simpa [validNativeQuery] using hv
      rw [if_neg hv]
      unfold nativeAfter
      dsimp only
      simp [hQ',show validNativeQuery (N,istar,decBin (nativeField 1 r.2),nativeField 2 r.2,clock.length) = false from hV,
        PMF.map,Function.comp_def,PMF.bind_const,unboundedObs]
  · have hQ' : nativeTag false (nativeField 0 r.2) = false := Bool.eq_false_of_not_eq_true hQ
    by_cases hS : nativeTag true tag = true
    · have hS' : nativeTag true (nativeField 0 r.2) = true := hS
      simp only [hQ',Bool.false_eq_true,if_false,hS',if_true]
      let S := decSet arg
      by_cases hv : S ⊆ Finset.Icc 1 N ∧
          ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
      · have hV : validNativeSet (N,istar,payload,arg) = true := (validNativeSet_iff _ _ _ _).2 hv
        rw [if_pos hv]
        by_cases h0 : rem = 0
        · rw [if_pos h0]
          unfold nativeAfter
          dsimp only
          simp [hQ',h0,unboundedObs,fairOutcome,PMF.bind_const]
        · rw [if_neg h0]
          have hPos : 0 < rem := Nat.pos_of_ne_zero h0
          unfold nativeAfter
          dsimp only
          simp only [hQ',Bool.false_eq_true,if_false,hS',show validNativeSet (N,istar,payload,nativeField 1 r.2) = true from hV,
            hPos,decide_true,Bool.true_and,if_true,PMF.bind_map,Function.comp_def]
          apply congrArg (PMF.bind (AvgPHETH.uniformDist aux.length))
          funext v
          rw [← reactiveStep_uniform _ _ (A.p.eval clock.length) r.1 (k (ctx,nativeField 1 r.2,v)) le_rfl,PMF.bind_map]
          apply congrArg (PMF.bind (AvgPHETH.uniformDist (A.p.eval clock.length)))
          funext w
          dsimp only [Function.comp_def]
          rw [lastOutcome_explicit]
          congr 1
          funext b
          split <;> rfl
      · have hV : validNativeSet (N,istar,payload,arg) = false :=
          Bool.eq_false_of_not_eq_true ((validNativeSet_iff _ _ _ _).not.mpr hv)
        rw [if_neg hv]
        unfold nativeAfter
        dsimp only
        simp [hQ',show validNativeSet (N,istar,payload,nativeField 1 r.2) = false from hV,
          unboundedObs,fairOutcome,PMF.bind_const]
    · have hS' : nativeTag true (nativeField 0 r.2) = false := Bool.eq_false_of_not_eq_true hS
      unfold nativeAfter
      dsimp only
      simp [hQ',hS',unboundedObs,fairOutcome,PMF.bind_const]
private theorem decPMove_setS_raw (w : Str) (S : Finset ℕ) (h : decPMove w = .setS S) :
    S = decSet (nativeField 1 w) := by
  rw [decPMove_ifs] at h
  split at h
  · contradiction
  · split at h
    · exact (PMove.setS.inj h).symm
    · contradiction

private theorem idealConditional_eq (E : PPS) (A : RestrictedDec.Adversary)
    (lam N istar rem : ℕ) (crs msk : Str) (payload : Bool)
    (reject : Str → Bool) (state input : Str) :
    (abortStep E A lam N crs msk istar payload reject rem state input).map (encodeOutcome rem) =
      (A.activate lam state input).bind fun r =>
        conditionalOutcome A lam N istar rem payload r (E.skEnc lam N crs msk)
          (fun raw => E.kgen lam N crs msk (decSet raw)) reject := by
  unfold abortStep
  rw [PMF.map_bind]
  apply congrArg (PMF.bind (A.activate lam state input))
  funext r
  unfold conditionalOutcome
  have hFair (count : ℕ) :
      ((PMF.uniformOfFintype Bool).map (Sum.inl : Bool → PPSOutcome)).map (encodeOutcome count) =
        fairOutcome := by
    rw [PMF.map_comp]
    rfl
  cases h : decPMove r.2 with
  | guess b => exact hFair rem
  | query i mu =>
    dsimp only
    by_cases hV : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
    · simp only [if_pos hV,PMF.map_bind]
      change (E.skEnc lam N crs msk i mu).bind _ =
        (E.skEnc lam N crs msk i mu).bind (PMF.pure ∘ encOutcome reject rem r.1)
      apply congrArg (PMF.bind (E.skEnc lam N crs msk i mu))
      funext ct
      unfold encOutcome
      cases hJ : reject ct <;> simp [hJ,PMF.pure_map,encodeOutcome]
    · simp only [if_neg hV]
      exact PMF.pure_map _ _
  | setS S =>
    dsimp only
    rw [← decPMove_setS_raw r.2 S h]
    by_cases hV : S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
    · simp only [if_pos hV,PMF.map_bind]
      cases rem with
      | zero =>
        dsimp only
        rw [if_pos rfl,PMF.bind_const]
        exact hFair 0
      | succ n =>
        simp only [Nat.succ_ne_zero,if_false]
        apply congrArg (PMF.bind (E.kgen lam N crs msk S))
        funext sk
        rw [PMF.map_bind]
        apply congrArg (PMF.bind (A.activate lam r.1 sk))
        funext z
        unfold Function.comp lastOutcome
        cases decPMove z.2
        · exact hFair _
        · exact hFair _
        · exact PMF.pure_map _ _
    · simp only [if_neg hV]
      exact hFair rem

/-- The compiled PPS transition inherits the larger of any two primitive
sampler error bounds. The other branches and adversary actions are exact. -/
theorem nativeStep_approx (A : RestrictedDec.Adversary) (E : PPS)
    (e : NativeEnc) (k : NativeKey) (j : NativeReject)
    (clock aux cap ctx crs msk : Str) (N istar rem : ℕ) (payload : Bool)
    (state input : Str) (ε : ℝ≥0∞)
    (hEmpty : ∀ t, t.length ≤ A.p.eval clock.length → (ppsFrame rem t []).length ≤ cap.length)
    (hCap : ∀ t i mu v, t.length ≤ A.p.eval clock.length →
      (ppsFrame rem t (e (ctx,i,mu,v))).length ≤ cap.length)
    (hEnc : ∀ i mu, i ∈ Finset.Icc 1 N → i ≠ istar → mu.length = clock.length →
      EventApprox ((AvgPHETH.uniformDist aux.length).map (fun v => e (ctx,i,mu,v)))
        (E.skEnc clock.length N crs msk i mu) ε)
    (hKey : ∀ raw, decSet raw ⊆ Finset.Icc 1 N →
      ((payload = true ∧ istar ∉ decSet raw) ∨ (payload = false ∧ istar ∈ decSet raw)) →
      EventApprox ((AvgPHETH.uniformDist aux.length).map (fun v => k (ctx,raw,v)))
        (E.kgen clock.length N crs msk (decSet raw)) ε) :
    let n := A.p.eval clock.length
    let cfg : Config := (nativeContext clock (encBin N) (encBin istar) [payload] aux ctx,
      cap,List.replicate (n+aux.length+n+1) false)
    EventApprox (compiledStepLaw (nativeStep A e k j) cfg (ppsFrame (rem+1) state input))
      ((abortStep E A clock.length N crs msk istar payload (fun ct => j (ctx,ct)) rem state input).map
        (encodeOutcome rem)) ε := by
  dsimp only
  rw [nativeStep_joint,idealConditional_eq]
  let Source := A.activate clock.length state input
  let rej (ct : Str) := j (ctx,ct)
  let eP (i : ℕ) (mu : Str) := (AvgPHETH.uniformDist aux.length).map (fun v => e (ctx,i,mu,v))
  let kP (raw : Str) := (AvgPHETH.uniformDist aux.length).map (fun v => k (ctx,raw,v))
  let q (r : Str × Str) := conditionalOutcome A clock.length N istar rem payload r eP kP rej
  have hQ :
      (Source.bind fun r =>
          (AvgPHETH.uniformDist aux.length).bind fun v =>
            (AvgPHETH.uniformDist (A.p.eval clock.length)).bind fun w =>
              (PMF.uniformOfFintype Bool).map (fun b =>
                observe (nativeContext clock (encBin N) (encBin istar) [payload] aux ctx,cap,
                  List.replicate (A.p.eval clock.length + aux.length + A.p.eval clock.length + 1) false)
                  (nativeAfter A e k j (clock,N,istar,payload,ctx,rem,r,v,w,b)))) =
        Source.bind q := by
    apply bind_congr_on_support
    intro r hr
    have hLength := state_length_of_activate_support _ _ _ _ _ hr
    calc
      _ = (AvgPHETH.uniformDist aux.length).bind (fun v =>
          (AvgPHETH.uniformDist (A.p.eval clock.length)).bind fun w =>
            (PMF.uniformOfFintype Bool).map (fun b =>
              unboundedObs (nativeAfter A e k j (clock,N,istar,payload,ctx,rem,r,v,w,b)))) := by
        apply congrArg (PMF.bind (AvgPHETH.uniformDist aux.length))
        funext v
        apply congrArg (PMF.bind (AvgPHETH.uniformDist (A.p.eval clock.length)))
        funext w
        congr 1
        funext b
        exact observe_eq_of_cap _ _ (nativeAfter_length_bound A e k j clock ctx cap N istar rem payload
          r v w b (hEmpty _ hLength) (fun i mu => hCap _ i mu v hLength))
      _ = q r := compiledConditional_eq A e k j clock aux ctx N istar rem payload r
  rw [hQ]
  apply EventApprox.bind_kernel
  intro r
  unfold q conditionalOutcome
  cases h : decPMove r.2 with
  | guess b => exact EventApprox.refl _ _
  | query i mu =>
    by_cases hv : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = clock.length
    · simp only [if_pos hv]
      exact (hEnc i mu hv.1 hv.2.1 hv.2.2).map _
    · simp only [if_neg hv]
      exact EventApprox.refl _ _
  | setS S =>
    have hRaw := decPMove_setS_raw r.2 S h
    by_cases hv : S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
    · simp only [if_pos hv]
      split
      · exact EventApprox.refl _ _
      · rw [hRaw] at hv
        exact (hKey _ hv.1 hv.2).bind_input _
    · simp only [if_neg hv]
      exact EventApprox.refl _ _

end PPSLattice.ReactiveTape

open PPSLattice PPSLattice.ReactiveTape in
theorem solution (A : RestrictedDec.Adversary) (e : NativeEnc) (k : NativeKey) (j : NativeReject)
    (hA : Poly A.f) (he : Poly e) (hk : Poly k) (hj : Poly j) :
    Poly (nativeStep A e k j) ∧ ∀ (E : PPS)
    (clock aux cap ctx crs msk : Str) (N istar rem : ℕ) (payload : Bool)
    (state input : Str) (ε : ℝ≥0∞)
    (hEmpty : ∀ t, t.length ≤ A.p.eval clock.length → (ppsFrame rem t []).length ≤ cap.length)
    (hCap : ∀ t i mu v, t.length ≤ A.p.eval clock.length →
      (ppsFrame rem t (e (ctx,i,mu,v))).length ≤ cap.length)
    (hEnc : ∀ i mu, i ∈ Finset.Icc 1 N → i ≠ istar → mu.length = clock.length →
      EventApprox ((AvgPHETH.uniformDist aux.length).map (fun v => e (ctx,i,mu,v)))
        (E.skEnc clock.length N crs msk i mu) ε)
    (hKey : ∀ raw, decSet raw ⊆ Finset.Icc 1 N →
      ((payload = true ∧ istar ∉ decSet raw) ∨ (payload = false ∧ istar ∈ decSet raw)) →
      EventApprox ((AvgPHETH.uniformDist aux.length).map (fun v => k (ctx,raw,v)))
        (E.kgen clock.length N crs msk (decSet raw)) ε), let n := A.p.eval clock.length
    let cfg : Config := (nativeContext clock (encBin N) (encBin istar) [payload] aux ctx,
      cap,List.replicate (n+aux.length+n+1) false)
    EventApprox (compiledStepLaw (nativeStep A e k j) cfg (ppsFrame (rem+1) state input))
      ((abortStep E A clock.length N crs msk istar payload (fun ct => j (ctx,ct)) rem state input).map
        (encodeOutcome rem)) ε := by
  refine ⟨nativeStep_poly A hA e he k hk j hj,?_⟩
  intro E clock aux cap ctx crs msk N istar rem payload state input ε hEmpty hCap hEnc hKey
  exact nativeStep_approx A E e k j clock aux cap ctx crs msk N istar rem payload state input ε
    hEmpty hCap hEnc hKey
