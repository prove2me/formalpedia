-- Prove2me | Theorems.hex_27.hex_48.Thm_NetworkEquilibriumCLS_LinearNash_NetEOL_approxquad_to_eol
-- name    : NetworkEquilibriumCLS.LinearNash.NetEOL.approxquad_to_eol
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:20.448456+00:00
-- url     : https://prove2.me/theorems/2748405b-d489-4007-8fc9-bdfe38649b67
-- title:
--   Approximate box-KKT points of explicit quadratics can be found in PPAD
-- statement:
--   Let $p(z)=\tfrac12z^\top Qz+c^\top z$ be an explicit rational quadratic on $[0,1]^m$ and let $\varepsilon>0$ be rational. The problem of finding a rational $\varepsilon$-KKT point of $p$, that is, $z\in[0,1]^m$ with
--   $$z_i>0\Rightarrow \partial_ip(z)\le\varepsilon,\qquad z_i<1\Rightarrow\partial_ip(z)\ge-\varepsilon\qquad(i\le m),$$
--   polynomial-time reduces to End-of-Line.
--
--   Such points are the approximate fixed points of the Lipschitz map $z\mapsto \mathrm{clip}_{[0,1]^m}(z-\nabla p(z)/L)$, so the statement is the standard PPAD membership of approximate Brouwer fixed points (via Sperner's lemma on a fine grid). It is the approximation half of the membership $\textsf{Quadratic-KKT}\in\textsf{PPAD}$ used by FGHS25 and the mission paper.
--
--   **Formalization Note** The instance is `encQuadratic p ++ encRat ε` (the problem `approxQuadSearch`); $m=0$ is allowed.
-- source:
--   Membership of linear network congestion games in PPAD, cited in §5 (Proof of Theorem 5.1: 'Membership in CLS is known from existing results [Daskalakis–Papadimitriou 2011; Filos-Ratsikas–Hansen–Høgh–Hollender 2024]') of the mission paper; exact rounding after Etessami–Yannakakis 2010 as in FGHS25 Lemma A.1

import Mathlib
import Definitions.hex_a0.hex_b7.Def_NetworkEquilibriumCLS_LinearNash_NetEOL
import Definitions.hex_7b.hex_8d.Def_QuasiStrictNE_EndOfLine

namespace NetworkEquilibriumCLS.LinearNash.NetEOL

theorem approxquad_to_eol : SearchReduces approxQuadSearch QuasiStrictNE.EndOfLine := by sorry

end NetworkEquilibriumCLS.LinearNash.NetEOL
