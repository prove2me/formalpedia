-- Prove2me | Theorems.hex_37.hex_47.Thm_ssc_d1_machine_original_value
-- name    : ssc_d1_machine_original_value
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:03:28.280526+00:00
-- url     : https://prove2.me/theorems/37477913-2b60-5a6f-8be5-254c75200ab6
-- title:
--   Calling and lifting an original vertex
-- statement:
--   The leaf reads incident bits, invokes the supplied machine, and returns its frozen value at the current precision. The tape bound is independent of the evaluator's time.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_c4.hex_a0.Def_SscOriginalValue

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

theorem ssc_d1_machine_original_value {states : ℕ} (M : Machine states) : ∃ D E : ℕ,
    ∀ {f : Polynomial ℤ} (mon : f.Monic) {n d k q A b : ℕ} (I : Input) (entry : Entry I)
    (eval : Evaluates M A b I entry) (v : Vertex I) (port : List (Fin n)) (x : Fin n→Bool)
    (tail : List Bool) (s : Store 32) (B : ℕ),
    let size := I.s+(encode I).length+2
    let localSpace := 19*(B^D+B+1)+B^D+8*size^b+12
    let workspace := 35*(B+1)+localSpace+2
    let budget := workspace^E
    let val := entry v (port.map x)
    let frozen := freezeEntry mon (k+1) I.prec (intoTower (integralModulus f (ZMod (2^I.prec))) (k+1) val)
    f.natDegree=d+1 → 0<I.prec → I.ell=k+1 → 2≤B → Fits s B → port.length=(ports I v).length →
    s 0=VertexRecord.withPorts port (OriginalFetch.tag I d k v)++tail →
    s 1=NativeStack.bodyBits (encode I) → s 11=List.ofFn x →
    (s 16).length=I.prec → (s 17).length=q → (s 18).length=(d+1)*q → (s 19).length=k+1 →
    ∃ (vtime steps : ℕ) (out : Store 32),
      (vtime:ℝ)≤(size:ℝ)^b*(2:ℝ)^((A:ℝ)*(I.s:ℝ)^(9/10:ℝ)) ∧
      steps≤B^D+4*vtime+7*size^b+budget+16 ∧
      (OriginalValue.routine M).Returns (workspace+budget+1) (ListRegisterProgram.wordStore s) steps (ListRegisterProgram.wordStore out) ∧
      out 0=tail ∧ out 1=s 1 ∧ out 11=s 11 ∧ out 20=(TapeCodec.block d k q).write
        (RingCode.encodeTower d k mon q (towerTransfer (residueHom q) f (k+1) frozen)) := by sorry
