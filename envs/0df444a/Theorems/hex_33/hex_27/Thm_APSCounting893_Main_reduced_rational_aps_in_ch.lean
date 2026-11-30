-- Prove2me | Theorems.hex_33.hex_27.Thm_APSCounting893_Main_reduced_rational_aps_in_ch
-- name    : APSCounting893.Main.reduced_rational_aps_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T09:49:46.370146+00:00
-- url     : https://prove2.me/theorems/33273610-0062-5124-bef3-9b6e617d41ca
-- title:
--   Approximate satisfiability of reduced rational circuits is in the counting hierarchy
-- statement:
--   There is one total language $L$ in the counting hierarchy that decides APS for every reduced rational circuit:
--   $$
--   L(\operatorname{encode}(I))\iff 0\in\overline{F_I(\mathbb C^n)}^{\,\mathrm{Zar}}.
--   $$
--   A reduced circuit is division-free and valid, has $n\ge1$ inputs and $n+1$ outputs, and its polynomial image closure has dimension $n$. The hierarchy level and total deciding language are fixed independently of the circuit and its encoded length. Answers on words outside these promises are unrestricted.
--
--   This is the reduced rational-circuit branch of the proof of Theorem 1.3, after input reduction and before the representation and coefficient-field extensions. The randomized algorithm is implemented by a uniform polynomial-time query function and a strict majority over a fixed polynomial number of unbiased random bits.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Equation (3.2), Section 6.2 Equations (6.2)–(6.4), and proof of Theorem 1.3, printed pp. 15, 24–27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.reduced_rational_aps_in_ch :
    ∃ L : Language, InCountingHierarchy L ∧
      ∀ I : ReducedCircuit, L I.C.encode ↔ hasAPS I.rawMap.F := by sorry
