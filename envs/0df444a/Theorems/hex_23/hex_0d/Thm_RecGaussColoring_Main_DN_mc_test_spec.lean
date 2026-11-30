-- Prove2me | Theorems.hex_23.hex_0d.Thm_RecGaussColoring_Main_DN_mc_test_spec
-- name    : RecGaussColoring.Main.DN.mc_test_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:02:50.143862+00:00
-- url     : https://prove2.me/theorems/230d42e1-696b-5f31-97a3-a853f6a723f4
-- title:
--   Blum's multichromatic test: sound outputs and conclusiveness
-- statement:
--   Throughout, $\mathrm{alg}_P$ and its subroutines are the algorithm of the definition file `Def_RecGaussColoring_Main_DN_Alg` (KTY24, Algorithms 1–4, with Blum's subroutines and integer thresholds); $kk=\lfloor n^{a_{\mathrm{out}}/Q}\rfloor$ is the progress target and $\Psi=\lfloor n^{a_\Psi/Q}\rfloor$ Blum's parameter.
--
--   For every vertex set $X$:
--   1. if the test returns $\mathrm{prog}(\mathrm{out})$, then $\mathrm{out}$ is progress towards a $kk$-colouring with constant $1$;
--   2. if the test returns "multichromatic", then in every proper 3-colouring $X$ contains two vertices of different colours;
--   3. if $|X|\ge\Psi\ge1$ and $2n\le kk^2\Psi$, the test does not return "unknown".
--
--   This is Blum's multichromatic test in the integer-threshold form used throughout the algorithm.
-- source:
--   A. Blum, New approximation algorithms for graph coloring, J. ACM 41(3) (1994), author version cs.cmu.edu/~avrim/Papers/coloring_worstcase.pdf, Corollary 4 (p. 9); Kawarabayashi–Thorup–Yoneda, Better coloring of 3-colorable graphs, arXiv:2406.00357 (2024), Lemma 5

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN

open RecGaussColoring.Main

theorem mc_test_spec (P : Prm) (I : Graph3) (X : Finset (Fin I.n)) :
    (∀ out, mcTest I P X = MCRes.prog out → IsProgress 1 (P.kk I.n : ℝ) I out) ∧
    (mcTest I P X = MCRes.multi → ∀ color : Fin I.n → Fin 3,
      (∀ i j, I.G.Adj i j → color i ≠ color j) → ∃ x ∈ X, ∃ y ∈ X, color x ≠ color y) ∧
    (P.psi I.n ≤ X.card → 1 ≤ P.psi I.n → 2 * I.n ≤ P.kk I.n ^ 2 * P.psi I.n →
      mcTest I P X ≠ MCRes.unknown) := by sorry

end RecGaussColoring.Main.DN
