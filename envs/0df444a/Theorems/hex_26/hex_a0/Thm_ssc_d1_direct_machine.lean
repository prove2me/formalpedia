-- Prove2me | Theorems.hex_26.hex_a0.Thm_ssc_d1_direct_machine
-- name    : ssc_d1_direct_machine
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:19:13.427943+00:00
-- url     : https://prove2.me/theorems/26a095fb-0e37-52d8-9cb9-85046db332f1
-- title:
--   Direct contraction from the original input
-- statement:
--   One deterministic four-symbol TM contracts every admissible input directly in polynomial space, with the explicit combined exponent for enumerating its edges and running its entry evaluator.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_66.hex_0b.Def_SscRootDriver
import Definitions.hex_4f.hex_a7.Def_SscQueryLayout
import Definitions.hex_79.hex_cb.Def_SscReachableLeaf

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

theorem ssc_d1_direct_machine (C A b vdeg : ℕ) (density : 0<C) {q} (M : Machine q) :
    ∃ (states : ℕ) (solver : Machine states) (D : ℕ),
      ∀ (I : Input) (entry : Entry I),Admissible C vdeg I → Evaluates M A b I entry →
        let N := I.s+(encode I).length+2
        ∃ t≤N^D*2^(ReachableLeaf.originalWidth A I.s+I.edges),
          HaltsUsing solver (encode I) (fun bits=>bits=record I (value I entry)) t (N^D) := by sorry
