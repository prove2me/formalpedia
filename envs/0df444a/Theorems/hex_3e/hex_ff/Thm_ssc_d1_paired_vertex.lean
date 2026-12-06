-- Prove2me | Theorems.hex_3e.hex_ff.Thm_ssc_d1_paired_vertex
-- name    : ssc_d1_paired_vertex
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:13.668266+00:00
-- url     : https://prove2.me/theorems/3effafb3-5957-5c34-8a23-e6ea9855c1af
-- title:
--   Complete protected evaluation from the saved two-cell query layout
-- statement:
--   On the saved query layout with an empty work cell after every symbol, one ordinary single-tape machine initializes its work track, invokes the prescribed evaluator and returns its exact coefficient bits. The original query survives, within an explicit head interval and at most 5n+4 plus twice the evaluator's transition bound.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, finite-state vertex subroutine. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_02.hex_76.Def_SscFillTrack
import Definitions.hex_b7.hex_c1.Def_SscContraction
import Definitions.hex_e3.hex_21.Def_SscPost

theorem ssc_d1_paired_vertex {q : ℕ} (M : Ssc.Machine q) (A b : ℕ) (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I)
    (positive : 0<I.s) (evaluation : Ssc.D1.Evaluates M A b I entry) (v : Ssc.D1.Vertex I)
    (args : List Bool) (arity : args.length=(Ssc.D1.ports I v).length) :
    let word := Ssc.D1.query I v args
    let n := word.length
    let N := I.s+(Ssc.D1.encode I).length+2
    let space := N^b
    let bits := I.ell*I.prec
    let lo := min (-1:ℤ) (1-2*(space:ℤ))
    let hi := max (2*(n:ℤ)+1) (1+2*((space:ℤ)+bits))
    let code := Ssc.sequenceTM Ssc.fillMachine (Ssc.trackMachine M)
    ∃ (steps : ℕ) (finish : Ssc.Cfg (27+(Ssc.trackStates q+1)) × ℤ),
      Ssc.Segment code lo hi (Turing.TM0.init (Ssc.queryTrack word),0) steps finish ∧
      Turing.TM0.step code finish.1=none ∧ Ssc.trackOutputAt finish.1 (Ssc.D1.record I (entry v args)) ∧
      (steps:ℝ)≤5*(n:ℝ)+4+2*((N:ℝ)^b*(2:ℝ)^((A:ℝ)*(I.s:ℝ)^(9/10:ℝ))) ∧
      ∀ j : ℤ, Ssc.cell finish (2*j)=Ssc.cell ((Turing.TM0.init word : Ssc.Cfg q),0) j := by sorry
