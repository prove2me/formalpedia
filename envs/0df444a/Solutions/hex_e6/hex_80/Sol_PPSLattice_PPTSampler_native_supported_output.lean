-- Prove2me | solution 1 for PPSLattice.PPTSampler.native_supported_output
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T23:21:08.540298+00:00
-- url     : https://prove2.me/submissions/617bad3e-e0db-49c6-9fc4-3b3456d9aaf9

import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable

set_option autoImplicit false
set_option maxHeartbeats 500000
open Polynomial PPSLattice QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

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
private noncomputable def tupPolyProgram : PolyProgram (encodeList id) id tup :=
  tupleEncodeTransducer.program.recode (encodeList id) (fun _ => rfl) run_tupleEncode

private theorem poly_tup : Poly tup := by
  let q : PolyProgram (encodeList (encodeList encodeBool)) id tup :=
    ((BooleanLists.unpackProgram.listMap []).comp tupPolyProgram).congr tup (fun _ => by simp)
  exact ⟨q.comp BooleanLists.packProgram⟩

end BeyondDS

/-- An exact unary polynomial clock can be generated using only concatenation of
polynomially many fixed bits. This makes an all-zero fair tape available in polynomial time. -/
private theorem nativeUnaryClock (p : ℕ[X]) :
    ∃ f : Str → Str, Poly f ∧ ∀ w, f w = List.replicate (p.eval w.length) false := by
  have power (d : ℕ) :
      ∃ f : Str → Str, Poly f ∧ ∀ w, f w = List.replicate (w.length^d) false := by
    induction d with
    | zero =>
      exact ⟨fun _ => [false], OAI.MetricKMedian.Binary.Automatic.Poly.const [false], by simp⟩
    | succ d ih =>
      obtain ⟨g, hg, ge⟩ := ih
      let f := fun w : Str => w.flatMap (fun _ => g w)
      have hf : Poly f := Poly.list_flatMap (f := fun (w : Str) (_ : Bool) => g w)
        (Poly.comp hg Poly.fst) Poly.identity
      refine ⟨f,hf,?_⟩
      intro w
      simp only [f,ge,pow_succ]
      have hd (xs : Str) :
          (xs.flatMap (fun _ => List.replicate (w.length^d) false)) =
            List.replicate (w.length^d*xs.length) false := by
        induction xs with
        | nil => simp
        | cons b bs ih' => simp [List.flatMap_cons, ih', Nat.mul_succ, Nat.add_comm]
      exact hd w
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨f,hf,he⟩ := ihp
    obtain ⟨g,hg,hd⟩ := ihq
    refine ⟨fun w => f w ++ g w, Poly.comp Poly.list_append (Poly.pair hf hg), ?_⟩
    intro w
    simp only [he,hd,Polynomial.eval_add,List.replicate_add]
  | monomial d a =>
    obtain ⟨f,hf,he⟩ := power d
    let rep := (List.replicate a false : Str)
    let g := fun w : Str => rep.flatMap (fun _ => f w)
    have hg : Poly g := by
      exact Poly.list_flatMap (f := fun w (_ : Bool) => f w)
        (Poly.comp hf Poly.fst) (OAI.MetricKMedian.Binary.Automatic.Poly.const rep)
    refine ⟨g,hg,?_⟩
    intro w
    simp only [g, Polynomial.eval_monomial, he]
    have ht (xs : Str) :
        (xs.flatMap (fun _ => List.replicate (w.length^d) false)) =
          List.replicate (xs.length*w.length^d) false := by
      induction xs with
      | nil => simp
      | cons b bs ih' => simp [List.flatMap_cons, ih', Nat.succ_mul, Nat.add_comm]
    simpa [rep] using ht rep

theorem solution {ι : Type} {code : ι → Str} {law : ι → PMF Str}
    (h : PPTSampler code law) : ∃ f : Str → Str, Poly f ∧ ∀ a, f (code a) ∈ (law a).support := by
  obtain ⟨machine,p,hm,he⟩ := h
  obtain ⟨clock,hClock,heClock⟩ := nativeUnaryClock p
  let f := fun w => machine (BeyondDS.tup [w,clock w])
  have hargs : Poly (fun w : Str => [w,clock w]) :=
    Poly.comp Poly.list_cons (Poly.pair Poly.identity
      (Poly.comp Poly.list_cons (Poly.pair hClock (OAI.MetricKMedian.Binary.Automatic.Poly.const []))))
  have hf : Poly f := Poly.comp (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hm)
    (Poly.comp BeyondDS.poly_tup hargs)
  refine ⟨f,hf,?_⟩
  intro a
  rw [he a]
  refine (PMF.mem_support_map_iff _ _ _).mpr ⟨fun _ => false, by simp, ?_⟩
  simp [f, heClock, List.ofFn_const]
