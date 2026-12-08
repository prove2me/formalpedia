-- Prove2me | Theorems.hex_2e.hex_71.Thm_TCS500_Atlas_TCS7272
-- name    : TCS500.Atlas.TCS7272
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:38.591937+00:00
-- url     : https://prove2.me/theorems/2e714cd1-6a33-5152-ad83-cc7ef07093c8
-- title:
--   Noninteractive SZK versus SZK (TCS-7272)
-- statement:
--   Does NISZK equal SZK? Equivalently, does there exist a uniform deterministic polynomial-time reduction that maps every promised pair of sampling circuits X,Y to a sampling circuit Z, preserving the near/far promises specified below?
--
--   A sampling circuit is a finite acyclic Boolean circuit with AND and OR gates of fan-in two, NOT gates, constants, a specified list of random input bits and an ordered list of output bits. Its description explicitly lists gates and wires in binary. Fresh independent uniform bits are supplied to all random inputs; the output distribution is the resulting distribution on bit strings. X and Y may have different numbers of random inputs but have the same output length. For finite distributions P,Q on the same set, $d_{\mathrm{TV}}(P,Q)=\tfrac12\sum_z|P(z)-Q(z)|$. The source convention for Statistical Difference has YES instances with $d_{\mathrm{TV}}(X,Y)<1/3$ and NO instances with $d_{\mathrm{TV}}(X,Y)>2/3$. Inputs between these promises impose no correctness obligation. The reduction outputs one circuit Z with $m\ge 3$ output bits. On every YES input require $d_{\mathrm{TV}}(Z,U_{m})<1/m$; on every NO input require $d_{\mathrm{TV}}(Z,U_{m})>1- 1/m$, where $U_{m}$ is uniform on $\{0,1\}^{m}$. The reduction runs in a fixed polynomial of the combined encoded input length on every syntactically valid input, including inputs outside the promise; writing Z and all its input/output nodes counts in that time. It receives no advice or sampling oracle. These are the source’s Statistical Difference and Statistical Difference from Uniform promise problems. Their completeness under deterministic polynomial-time many-one reductions makes existence of this reduction equivalent to the original class equality. Thus the complete-problem formulation fixes the question without having to choose a new auxiliary-input or setup convention for protocols.
--
--   Provide a Lean proof of a deterministic uniform polynomial-time many-one reduction satisfying both stated promises, or a Lean proof that such a reduction does not exist. The source’s complete-problem equivalence identifies these alternatives with equality or inequality of NISZK and SZK. Randomized reductions or computational zero knowledge concern different targets.
-- source:
--   TCS-7272, Noninteractive SZK versus SZK, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7272. Oded Goldreich; Amit Sahai; Salil Vadhan Can Statistical Zero-Knowledge Be Made Non-Interactive? or On the Relationship of SZK and NISZK, Definitions of NISZK and SZK and their relationship. https://doi.org/10.1007/3-540-48405-1_30. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Circuits.lean (Atlas500.B.tcs7272).

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations

theorem TCS500.Atlas.TCS7272 :
    Atlas500.B.tcs7272 := by sorry
