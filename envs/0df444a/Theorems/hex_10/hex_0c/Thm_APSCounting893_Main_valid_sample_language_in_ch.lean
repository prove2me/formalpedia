-- Prove2me | Theorems.hex_10.hex_0c.Thm_APSCounting893_Main_valid_sample_language_in_ch
-- name    : APSCounting893.Main.valid_sample_language_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T07:32:00.687495+00:00
-- url     : https://prove2.me/theorems/100c55d5-d8c6-5fae-b8a6-b75b3c152af7
-- title:
--   Exact recognition of reduced circuit sample encodings in the counting hierarchy
-- statement:
--   Let $D$ be the language of exactly the binary words that encode a reduced rational circuit and an integer sample tuple. A reduced circuit has a positive number $n$ of variables, is division-free and semantically valid, has $n+1$ output polynomials, and has image-closure dimension $n$. Its sample consists of $3n+1$ signed integers, with no geometric success promise. All circuit coordinates and integers use the prescribed canonical binary encodings. Then
--   $$D\in\mathrm{CH}.$$
--
--   Words that are not such encodings are rejected. This makes the validity domain explicit when restricting uniform resultant-coefficient languages to the actual reduced circuit samples of Theorem 6.4.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Sections 3.4 and 6, Lemma 6.1 (uniform image dimension), the reduced-circuit input preceding (6.3), and Theorem 6.4, printed pp. 15, 24–26. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is the exact encoded validity-domain recognition step for the reduced rational circuit/sample inputs.

import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.valid_sample_language_in_ch :
    InCountingHierarchy (fun x : Word=>
      ∃ (I : ReducedCircuit) (theta : SampleTuple I),x=encodeSample I theta) := by sorry
