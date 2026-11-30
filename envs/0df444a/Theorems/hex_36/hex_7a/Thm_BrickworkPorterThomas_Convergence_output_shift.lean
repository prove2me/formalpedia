-- Prove2me | Theorems.hex_36.hex_7a.Thm_BrickworkPorterThomas_Convergence_output_shift
-- name    : BrickworkPorterThomas.Convergence.output_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:50:04.823767+00:00
-- url     : https://prove2.me/theorems/367a3668-e78f-59a9-ba8f-e70239d7d5be
-- title:
--   Translation regularity of the brickwork output law from the inverse moment
-- statement:
--   Let $U\sim\mathcal C(l+1)$ on $n=2M$ qubits, $d=2^n$, $b$ an output string, $G_*$ the final-layer gate at position $p$ and $R$ the mass entering $G_*$ (with the entries of $b$ fixed outside the pair of $G_*$). If $\mathbb E[R^{-1}]\le Kd$, then the output law $P$ of $p_U(b)$ satisfies, for every $s\in\mathbb R$,
--
--   $$
--   d_{TV}\big(P,P(\cdot-s)\big)\le 3Kd\,|s| .
--   $$
--
--   Conditionally on all other gates, $p_U(b)=R\cdot B$ with $B\sim\mathrm{Beta}(1,3)$ (Lemma 5.2, Eq. (104)), whose translates satisfy $d_{TV}\le 3|s|/R$; averaging over the other gates gives the claim. This is the regularity that Lemma 5.2 expresses as $\|f'\|_{L^1}=3\mathbb E[R^{-1}]$.
-- source:
--   Sen, Hunter-Jones, Local random quantum circuits converge to the Porter-Thomas distribution in polynomial depth, STOC 2027 submission #118, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/118.pdf, Lemma 5.2, Eqs. (102)–(113), pp. 15–16

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist

namespace BrickworkPorterThomas.Convergence

open MeasureTheory

theorem output_shift (M l : ℕ) (b : Bits (2 * M)) (p : Fin M) (K : ℝ) (hM : 1 ≤ M)
    (hK : ∫⁻ g, (ENNReal.ofReal (finalGateMass p b g))⁻¹ ∂gateLaw M (l + 1) ≤
      ENNReal.ofReal (K * (2 : ℝ) ^ (2 * M))) (s : ℝ) :
    FoundationsRL.DECLower.tvDist (outputLaw M (l + 1) b) ((outputLaw M (l + 1) b).map (· + s)) ≤
      3 * K * (2 : ℝ) ^ (2 * M) * |s| := by sorry

end BrickworkPorterThomas.Convergence
