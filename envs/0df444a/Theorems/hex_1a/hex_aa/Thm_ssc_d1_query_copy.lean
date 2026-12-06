-- Prove2me | Theorems.hex_1a.hex_aa.Thm_ssc_d1_query_copy
-- name    : ssc_d1_query_copy
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:04.475523+00:00
-- url     : https://prove2.me/theorems/1aaab50a-f073-5e39-8deb-1437c543fe3a
-- title:
--   Copying an actual vertex query on one tape
-- statement:
--   For every input vertex of the stated arity, the copy machine preserves the original query including all internal delimiters and produces its exact duplicate. Its transition bound is quadratic and its visited tape interval is linear in the encoded network length.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, input preparation. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_95.hex_4a.Def_SscCopy
import Definitions.hex_b7.hex_c1.Def_SscContraction

theorem ssc_d1_query_copy (I : Ssc.D1.Input) (v : Ssc.D1.Vertex I) (args : List Bool)
    (arity : args.length=(Ssc.D1.ports I v).length) :
    let word := Ssc.D1.query I v args
    let n := word.length
    let m := (Ssc.D1.encode I).length
    let t := n*(2*n+6)+1
    let done := Ssc.copyCfg 8 .blank (.blank::word.reverse) word (n+1)
    n≤3*m+2 ∧ t≤(3*m+2)*(6*m+10)+1 ∧ Ssc.after Ssc.copyMachine word t=some done ∧
      Turing.TM0.step Ssc.copyMachine done.1=none ∧
      ∀ j ≤ t, ∀ c pos, Ssc.after Ssc.copyMachine word j=some (c,pos) → 0≤pos ∧ pos≤6*(m:ℤ)+5 := by sorry
