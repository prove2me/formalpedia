-- Prove2me | Theorems.hex_00.hex_6a.Thm_ChvatalOneHard398_SAT_Dec_decNext_polyTime
-- name    : ChvatalOneHard398.SAT.Dec.decNext_polyTime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:08:48.353057+00:00
-- url     : https://prove2.me/theorems/006ad312-bcc6-5c09-9b54-14b224ab2486
-- title:
--   Theorem 26 — the next-step map of the decoding algorithm runs in polynomial time
-- statement:
--   Let $f$ be a polynomial-time rounding map, from pairs $(x,\nu)$ of a BDD instance and a rational number to rounding data. For every threshold $N_0$, the next-step map $\texttt{decNext}\,N_0\,f$ of the decoding algorithm is computable in polynomial time. It reads an instance $x$ and the history of oracle answers, and it returns either the next query formula $F(p,h,H,D,t)$ or the final output vector.
--
--   $$\mathrm{PolyTime}\ \mathrm{enc}_{\mathrm{in}}\ \mathrm{enc}_{\mathrm{rd}}\ f\ \Longrightarrow\ \mathrm{PolyTime}\ (\mathrm{encStepIn}\ \mathrm{encBDD})\ (\mathrm{encStepOut}\ \mathrm{encFormula}\ \mathrm{encOutput})\ (\texttt{decNext}\ N_0\ f).$$
--
--   This is the running-time half of Theorem 26. One step computes determinants and adjugates, the maximal prime powers up to $2n$, the binary history bookkeeping, and the formula of Proposition 16. For $n<N_0$, it also runs a search over a box of constant size.
-- source:
--   Alberto Del Pia, 0/1 integer programming over polytopes of Chvátal rank one is as hard as lattice problems, STOC 2027 submission #398, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/398.pdf, Theorem 26 and its proof, pp. 30-33

import Mathlib
import Definitions.hex_66.hex_ed.Def_ChvatalOneHard398_SAT_DecAlg

namespace ChvatalOneHard398.SAT.Dec
open ChvatalOneHard398.SAT

theorem decNext_polyTime (N0 : ℕ) (f : RoundInput → RoundData)
    (hf : PolyTime encRoundInput encRoundData f) :
    PolyTime (encStepIn encBDD) (encStepOut encFormula encOutput) (decNext N0 f) := by sorry

end ChvatalOneHard398.SAT.Dec
