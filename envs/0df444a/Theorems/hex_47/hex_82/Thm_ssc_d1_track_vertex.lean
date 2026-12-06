-- Prove2me | Theorems.hex_47.hex_82.Thm_ssc_d1_track_vertex
-- name    : ssc_d1_track_vertex
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:23.8824+00:00
-- url     : https://prove2.me/theorems/4782ef5c-36c6-5033-8307-b75326327dc5
-- title:
--   Run the original D.1 vertex machine on a protected tape track
-- statement:
--   When one tape track contains the query, evaluating an original vertex takes at most twice its original time bound on a genuine four-symbol TM. The answer is returned on that track and the entire other track is preserved without a unary spacer.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, uniform input-vertex evaluation. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_de.hex_08.Def_SscTrack
import Definitions.hex_b7.hex_c1.Def_SscContraction

theorem ssc_d1_track_vertex {q : ℕ} (M : Ssc.Machine q) (A b : ℕ) (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I)
    (evaluation : Ssc.D1.Evaluates M A b I entry) (v : Ssc.D1.Vertex I) (args : List Bool)
    (arity : args.length=(Ssc.D1.ports I v).length) (base : ℤ) (start : Ssc.Cfg (Ssc.trackStates q) × ℤ) :
    let N := I.s+(Ssc.D1.encode I).length+2
    let space := N^b
    let bits := I.ell*I.prec
    Ssc.OnTrack base (-(space:ℤ)) ((space:ℤ)+bits) (Turing.TM0.init (Ssc.D1.query I v args),0) start →
      ∃ n finish, Ssc.Segment (Ssc.trackMachine M) (base-2*space) (base+2*((space:ℤ)+bits)) start n finish ∧
        Turing.TM0.step (Ssc.trackMachine M) finish.1=none ∧
        Ssc.trackOutputAt finish.1 (Ssc.D1.record I (entry v args)) ∧
        (n:ℝ)≤2*((N:ℝ)^b*(2:ℝ)^((A:ℝ)*(I.s:ℝ)^(9/10:ℝ))) ∧
        ∀ j : ℤ, Ssc.cell finish (base+2*j+1)=Ssc.cell start (base+2*j+1) := by sorry
