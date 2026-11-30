-- Prove2me | Theorems.hex_1f.hex_f6.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_seam_checks
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.seam_checks
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:00:57.271149+00:00
-- url     : https://prove2.me/theorems/1ff651c7-120c-44a9-b4a8-fb23ad7e555b
-- title:
--   Finite seam checks for the FGHS22 big-square labels
-- statement:
--   Finite verification behind the seam cases of Lemma 4.3 in FGHS22. Write $\ell_t(a,b)$ for the abstract boundary label of a big square of type $t$ at abstract coordinates $(a,b) \in \{0,\dots,18\}^2$ (Definition `FGHS22Seam`), and let $\mathrm{labCheck}$ be the local test that a grid cell, given its four corner labels and its four boundary flags, contains no KKT solution.
--
--   1. **Vertical seams.** For all types $t_L, t_R$ with $\mathrm{Rcls}(t_L) = \mathrm{Lcls}(t_R)$, every $a \in \{16,17\}$, every consecutive pair $(b, b')$ in `rowPairs`, and all bottom/top flags $B, T$:
--   $$\mathrm{labCheck}\big(\ell_{t_L}(a,b),\ \ell_{t_L}(a,b'),\ \ell_{t_R}(0,b),\ \ell_{t_R}(0,b'),\ \bot,\ \bot,\ B \wedge b = 0,\ T \wedge b' = 18\big) = \mathrm{true}.$$
--   2. **Horizontal seams.** The transposed statement for types $t_B, t_T$ with $\mathrm{Tcls}(t_B) = \mathrm{Bcls}(t_T)$; the left-boundary flag may be set only when $a = 0$ and both types are $E_2$ or $S$.
--   3. **Corners.** For $a, b \in \{16,17\}$ and every type $t$, the labels $\ell_t(a,b)$ and $\ell_t(a,0)$ equal $kL$ (black, pointing left), and so do $\ell_t(0,b)$ and $\ell_t(0,0)$ unless $t \in \{E_2, S\}$.
--   4. A cell whose four corners are all labelled $kL$ and which lies on no grid boundary passes the check.
--
--   Together with the edge-class agreement between neighbouring big squares (`seam_agree`), these facts prove that every grid cell straddling a seam passes the local check.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 4.1 (construction, Figures 5–9) and Section 4.3, proof of Lemma 4.3 (p. 42)

import Mathlib
import Definitions.hex_62.hex_9f.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Seam

namespace NetworkEquilibriumCLS.LinearNash.FGHS22
open Seam in
theorem seam_checks :
    (allT.all fun tL => allT.all fun tR => !(Rcls tL == Lcls tR) ||
    (hi.all fun a => rowPairs.all fun bb => fl.all fun B => fl.all fun T =>
      labCheck (albl tL a bb.1) (albl tL a bb.2) (albl tR 0 bb.1) (albl tR 0 bb.2) false false
        (B && bb.1 == 0) (T && bb.2 == 18))) = true ∧
    (allT.all fun tB => allT.all fun tT => !(Tcls tB == Bcls tT) ||
    (hi.all fun b => rowPairs.all fun aa => fl.all fun L => fl.all fun R =>
      labCheck (albl tB aa.1 b) (albl tT aa.1 0) (albl tB aa.2 b) (albl tT aa.2 0)
        (L && (aa.1 == 0 && e2s tB && e2s tT)) (R && aa.2 == 18) false false)) = true ∧
    (hi.all fun a => hi.all fun b => allT.all fun t =>
    albl t a b == kL && albl t a 0 == kL && (e2s t || (albl t 0 b == kL && albl t 0 0 == kL))) = true ∧
    labCheck kL kL kL kL false false false false = true := by sorry
end NetworkEquilibriumCLS.LinearNash.FGHS22
