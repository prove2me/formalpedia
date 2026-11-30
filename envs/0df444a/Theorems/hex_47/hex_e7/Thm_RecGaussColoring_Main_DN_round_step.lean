-- Prove2me | Theorems.hex_47.hex_e7.Thm_RecGaussColoring_Main_DN_round_step
-- name    : RecGaussColoring.Main.DN.round_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:02:49.943511+00:00
-- url     : https://prove2.me/theorems/47e779db-c891-5960-b0c8-5621d36be1da
-- title:
--   One outer round of KTY24: progress, or a regular structure with $|T_{j+1}|\le 10\sqrt{\Psi|T_j|}$
-- statement:
--   Throughout, $\mathrm{alg}_P$ and its subroutines are the algorithm of the definition file `Def_RecGaussColoring_Main_DN_Alg` (KTY24, Algorithms 1–4, with Blum's subroutines and integer thresholds); $kk=\lfloor n^{a_{\mathrm{out}}/Q}\rfloor$ is the progress target and $\Psi=\lfloor n^{a_\Psi/Q}\rfloor$ Blum's parameter.
--
--   Fix $\zeta>0$. There is $n_0$ such that the following holds for all $P$ and all graphs on $n\ge n_0$ vertices satisfying the global conditions. Let $(S,T,\delta)$ be a regular two-level structure with root $r_0$ and parameter $\Delta$ ($S\subseteq N(r_0)$, $S,T\ne\emptyset$, $\delta>0$, $d_T(s)\ge\Delta$ on $S$, $\delta<d_S(t)\le6\delta$ on $T$) satisfying the preconditions
--   $$n^{\zeta}\,\Psi\le\Delta,\qquad n^{\zeta}\,\Delta\le\delta\,\Psi .$$
--   Then one outer round (inner loop, best sparse or side cut, regularization) either outputs progress, or returns $(S',T',\delta')$ which is a regular two-level structure with root $r_0$ and parameter $\Delta n^{-\zeta}$ such that
--   $$|T'|\le 10\sqrt{\Psi|T|},\qquad \Delta\,\delta\,n^{-\zeta}\le\delta'\sqrt{\Psi|T|},\qquad \Delta^2\le 100\,\Psi\sqrt{\Psi|T|}.$$
--
--   This packages KTY24's analysis of round $j$: the inner loop never errs, every cut satisfies (9)–(11), the best cut obeys $|Y_j|\le 6\sqrt{\Psi|T_j|}$ (Lemma 14 with the corrected constant $6$), and regularization (Lemma 10) gives the next structure. The last inequality says that a round can only end without progress when $\Delta^2/(8\Psi)\le|Y_j|$.
-- source:
--   Kawarabayashi–Thorup–Yoneda, Better coloring of 3-colorable graphs, arXiv:2406.00357 (2024), §3–§5: Algorithms 1–4, invariants (i)–(vi), (9)–(11), Lemmas 9–14 and Lemma 15 (the "if" direction, here with explicit proof obligations); Kawarabayashi–Thorup, Combinatorial coloring of 3-colorable graphs, FOCS 2012, arXiv:1205.1254, Lemmas 3, 6, 7

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN

open RecGaussColoring.Main

theorem round_step (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ n₀ : ℕ, ∀ (P : Prm) (I : Graph3), n₀ ≤ I.n → GlobalOK P I →
      ∀ (r0 : Fin I.n) (S T : Finset (Fin I.n)) (δ : ℚ) (Δ : ℝ), RoundCore I r0 S T δ Δ →
        (I.n : ℝ) ^ ζ * (P.psi I.n : ℝ) ≤ Δ → (I.n : ℝ) ^ ζ * Δ ≤ (δ : ℝ) * (P.psi I.n : ℝ) →
        (∃ out, roundStep I P r0 S T δ = RStep.prog out) ∨
        ∃ (S' T' : Finset (Fin I.n)) (δ' : ℚ), roundStep I P r0 S T δ = RStep.next S' T' δ' ∧
          RoundCore I r0 S' T' δ' (Δ * (I.n : ℝ) ^ (-ζ)) ∧
          (T'.card : ℝ) ≤ 10 * Real.sqrt ((P.psi I.n : ℝ) * T.card) ∧
          Δ * (δ : ℝ) * (I.n : ℝ) ^ (-ζ) ≤ (δ' : ℝ) * Real.sqrt ((P.psi I.n : ℝ) * T.card) ∧
          Δ ^ 2 ≤ 100 * (P.psi I.n : ℝ) * Real.sqrt ((P.psi I.n : ℝ) * T.card) := by sorry

end RecGaussColoring.Main.DN
