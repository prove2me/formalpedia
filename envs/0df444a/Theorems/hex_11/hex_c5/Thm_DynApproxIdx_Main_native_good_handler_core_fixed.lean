-- Prove2me | Theorems.hex_11.hex_c5.Thm_DynApproxIdx_Main_native_good_handler_core_fixed
-- name    : DynApproxIdx.Main.native_good_handler_core_fixed
-- status  : Open
-- author  : @jonas
-- created : 2026-12-13T14:09:24.743947+00:00
-- url     : https://prove2.me/theorems/11c59914-6e24-581e-8c8a-29b044d4a135
-- title:
--   Good-path handler contract of the fixed-scale machine (corrected fallback windows)
-- statement:
--   The good-path handler contract for the fixed-scale machine, stated as a provable target.
--
--   There are a constant $c>1$ and an exponent $e$ such that for every failure exponent $b>0$ there are
--   controller parameters, and for every pair of baselines $d_0$, $C_0$ there are an accepted update
--   handler and an accepted residual-query handler, a space constant $K$ and a word-width constant $d$,
--   satisfying the following.  For every $k\ge 1$, every scale $s$, every $n_0$-restricted operation
--   sequence $\sigma$ and every word width at least $d\cdot\lceil\log_2(s+\text{maxLen}+\text{maxWord}+3)\rceil$,
--   writing $L=\log_2 s$, $F=c^kL^k/k!$ and $\text{space}=K\,s\,F\,L^e$, there are a fallback ledger
--   $(X,E,C)$, a coin-tape event of measure at least $1-s^{-b}$, and a tape-dependent image of the
--   maintained memory that is stable, is established by initialization, and has the fallback flag clear.
--   From every state satisfying the combined invariant, the dispatcher hands the operation to the gate;
--   on every tape the hand-off leaves room in the space bound, and from every configuration the gate can
--   produce, the accepted handler performs one step that either completes the operation with the next
--   invariant and the correct answer inside the residual budget
--   $K(F+\text{queryCharge})L^e-(\text{overhead}+4\,\text{charge})-\text{gateTime}$, or, off the good
--   event, stops without output in the re-entry configuration holding the exact fallback image of the
--   text before the operation.
--
--   This is the corrected form of `native_good_handler_core`.  That statement measured the fallback
--   windows by `maxLen + maxWord + 1`, where `maxWord` is the largest value delivered to the machine; a
--   restricted sequence may insert an arbitrarily large letter, so the requirement was unsatisfiable
--   against a space allowance that does not mention the alphabet.  Here the windows are
--   `patBound k σ = maxLen k σ + k`, which is what the fallback store actually holds: a snapshot of the
--   text and the pattern of a residual query, and $|P|\le|T|+k$ for every pattern not answered directly.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission, §3.2 (restricted variants, Lemma 3.5) and §9 (maintenance and query algorithm). Corrected restatement of DynApproxIdx.Main.native_good_handler_core.

import Definitions.hex_94.hex_bd.Def_DynApproxIdx_Main_NativeGoodHandlerCoreFix

namespace DynApproxIdx.Main

/-- The good-path handler contract of the fixed-scale machine, with the fallback windows measured in
characters (`patBound k σ = maxLen k σ + k`) rather than in the largest delivered word. -/
theorem native_good_handler_core_fixed : NativeGoodHandlerCoreFix.Spec := by sorry

end DynApproxIdx.Main
