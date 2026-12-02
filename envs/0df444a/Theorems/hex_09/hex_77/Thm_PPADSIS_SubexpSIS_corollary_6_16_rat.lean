-- Prove2me | Theorems.hex_09.hex_77.Thm_PPADSIS_SubexpSIS_corollary_6_16_rat
-- name    : PPADSIS.SubexpSIS.corollary_6_16_rat
-- status  : Open
-- author  : @arka
-- created : 2026-12-01T18:46:48.286045+00:00
-- url     : https://prove2.me/theorems/09773843-e242-5f8b-bb6e-de02fd2f0fa5
-- title:
--   Corollary 6.16 — a uuSNARG with height λ and leveraged state uniqueness from subexponentially hard SIS (rational constants)
-- statement:
--   This is the uuSNARG used by the main theorem: a uuSNARG with height bound $H(\lambda)=\lambda$ whose state uniqueness holds against adversaries of size $2^{\lambda}\cdot\mathrm{poly}(\lambda)$, based on subexponentially hard SIS (Theorem 6.15 and Corollary 6.16, with the parameter check from the proof of Corollary 7.9).
--
--   Let $e,\nu$ be rational constants with $0<e<5/9$ and $4e/5<\nu<1-e$, and assume Assumption 7.7 ($\mathsf{SIS}_e$ is $2^{n^\nu}$-hard for all parameters as in Assumption 3.5 with $q\le 2^{2\lceil n^e\rceil}$). Then there is a uuSNARG $\mathcal U$ for regular tree circuits (Definition 4.1: admissible height bound, completeness and succinctness) with
--   $$H(\lambda)=\lambda$$
--   such that, for every polynomial size bound $N$ and every constant $c$, $\mathcal U$ has $(s,\mathrm{negl})$-state uniqueness for the size bound $N$, where
--   $$s(\lambda)=(\lambda+2)^c\cdot 2^{\lambda}.$$
--
--   In the paper, $\mathcal U$ is Construction 5.8 instantiated with the SIS-based mergeable functional commitment of Section 6 for the parameter choice with $H=\lambda$. Its state uniqueness reduces to SIS (Theorem 6.15), and since $\nu>4e/5$ the required adversary size is below $2^{n^\nu}$ for large $\lambda$ (Corollary 6.16). This is exactly condition 2 of Theorem 4.7 (Corollary 4.8).
--
--   **Formalization Note** The statement asserts the existence of such a scheme rather than fixing Construction 5.8 in Lean. It takes Assumption 7.7 as its hypothesis, so it also covers the step in the proof of Corollary 7.9 that the construction's SIS parameters lie in the assumption's regime. The height bound is fixed to $H(\lambda)=\lambda$, the leveraged parameter choice, matching the difficulty $2^\lambda$ of Lemma 7.8.
-- source:
--   Choudhuri, PPAD Hardness from SIS, STOC 2027 submission (manuscript sha256 17abad73…), §6, Theorem 6.15 and Corollary 6.16; proof of Corollary 7.9

import Mathlib
import Definitions.hex_a3.hex_8f.Def_PPADSIS_SubexpSIS_UUSNARG
import Definitions.hex_58.hex_70.Def_PPADSIS_SubexpSIS_Assumption

namespace PPADSIS.SubexpSIS
open Polynomial

theorem corollary_6_16_rat (e ν : ℚ) (he₀ : 0 < e) (he₁ : e < 5 / 9) (hν₀ : 4 * e / 5 < ν)
    (hν₁ : ν < 1 - e) (h77 : Assumption77 (e : ℝ) (ν : ℝ)) :
    ∃ U : UUSNARG, U.IsUUSNARG ∧ (∀ lam, U.H lam = lam) ∧
      ∀ (N : ℕ[X]) (c : ℕ), ∃ δ : ℕ → ℝ, Negligible δ ∧
        U.StateUnique (fun lam => ((lam : ℝ) + 2) ^ c * 2 ^ U.H lam) δ N := by sorry

end PPADSIS.SubexpSIS
