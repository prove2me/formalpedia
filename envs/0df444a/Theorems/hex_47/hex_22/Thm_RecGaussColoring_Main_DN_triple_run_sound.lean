-- Prove2me | Theorems.hex_47.hex_22.Thm_RecGaussColoring_Main_DN_triple_run_sound
-- name    : RecGaussColoring.Main.DN.triple_run_sound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:02:50.152802+00:00
-- url     : https://prove2.me/theorems/47225f2a-98f4-5378-8b3b-8139b44ff76d
-- title:
--   Every output of a two-level-structure run is valid progress
-- statement:
--   Throughout, $\mathrm{alg}_P$ and its subroutines are the algorithm of the definition file `Def_RecGaussColoring_Main_DN_Alg` (KTY24, Algorithms 1–4, with Blum's subroutines and integer thresholds); $kk=\lfloor n^{a_{\mathrm{out}}/Q}\rfloor$ is the progress target and $\Psi=\lfloor n^{a_\Psi/Q}\rfloor$ Blum's parameter.
--
--   For every vertex $v$ and bin indices $i,j$, if the run on the candidate structure $(v,i,j)$ returns a list, that list is progress towards a $kk$-colouring:
--   $$\mathrm{tripleRun}_P(G,v,i,j)=\mathrm{some}(\mathrm{out})\ \Longrightarrow\ \mathrm{IsProgress}(1,kk,G,\mathrm{out}).$$
--
--   Type-1 and type-2 outputs are checked numerically by the algorithm. Same-colour outputs arise only when $U$ is multichromatic and cut-or-color reported "monochromatic" for every $t\in U$ with $S\subseteq N(r_0)$; by invariant (vi) of KTY24 and Lemma 9, $S$ is then monochromatic in every proper 3-colouring. This holds for every graph, without any degree assumption.
-- source:
--   Kawarabayashi–Thorup–Yoneda, Better coloring of 3-colorable graphs, arXiv:2406.00357 (2024), Algorithms 1–2, Lemma 9 and invariant (vi); A. Blum, New approximation algorithms for graph coloring, J. ACM 41(3) (1994), author version cs.cmu.edu/~avrim/Papers/coloring_worstcase.pdf, Lemma 11

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN

open RecGaussColoring.Main

theorem triple_run_sound (P : Prm) (I : Graph3) (v : Fin I.n) (i j : ℕ) (out : List ℤ)
    (h : tripleRun I P v i j = some out) : IsProgress 1 (P.kk I.n : ℝ) I out := by sorry

end RecGaussColoring.Main.DN
