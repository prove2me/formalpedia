-- Prove2me | Theorems.hex_37.hex_26.Thm_AgnGaussTomo_pure_gaussian_continuation
-- name    : AgnGaussTomo.pure_gaussian_continuation
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-09T01:56:53.188606+00:00
-- url     : https://prove2.me/theorems/37267de0-9291-5894-b616-3e4f485b5cf1
-- title:
--   Transporting a vacuum-local adaptive estimator to any pure Gaussian reference state
-- statement:
--   Fix any known $n$-mode pure Gaussian state $\pi$ and any $N$-copy adaptive measurement scheme whose decoder always outputs a pure Gaussian state. There is an $N$-copy scheme on the same outcome space, with a pure Gaussian decoder, which has the following property for every radius $r$, accuracy $\varepsilon$, and failure probability $\delta$.
--
--   Suppose the original scheme achieves infidelity at most $\operatorname{opt}_G(\sigma)+\varepsilon$ with probability at least $1-\delta$ for every input $\sigma$ within trace distance $r$ of the vacuum. Then, for every input $\rho$ within trace distance $r$ of $\pi$, the transformed scheme achieves
--   $$
--   \operatorname{infid}(\rho,\widehat\pi)\le \operatorname{opt}_G(\rho)+\varepsilon
--   $$
--   with probability at least $1-\delta$. Here $\operatorname{opt}_G$ is the least achievable infidelity over all pure Gaussian comparison states. The transformed measurements and decoder are fixed once $\pi$ and the original scheme are given.
-- source:
--   Auxiliary continuation lemma for Arulandu, Chen, Chen, Li and Ma, Finding Gaussian Structure in Bosonic States, arXiv:2610.06810, Theorem 3.8 and Proposition 3.15. The proof reuses the multimode Weyl-orbit argument in the public BosonicResources.one_mode_gaussian_trace_transfer proof and the positive symplectic minorant construction in AgnGaussTomo.gaussian_ordered_perturbation.

import Mathlib
import Definitions.hex_93.hex_6a.Def_AgnGaussTomo_Succeeds
import Definitions.hex_4a.hex_90.Def_AgnGaussTomo_vacuum
import Definitions.hex_e0.hex_db.Def_AgnGaussTomo_optG
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn AgnGaussTomo

theorem AgnGaussTomo.pure_gaussian_continuation {n N : ℕ} {O : Type} [MeasurableSpace O]
    (π : State (Occupation (Fin n))) (hπ : π ∈ OptGaussTomo.bosePure n)
    (S : AdaptiveScheme n N O) (est : (Fin N → O) → State (Occupation (Fin n)))
    (he : ∀ x, est x ∈ OptGaussTomo.bosePure n) :
    ∃ (T : AdaptiveScheme n N O) (out : (Fin N → O) → State (Occupation (Fin n))),
      (∀ x, out x ∈ OptGaussTomo.bosePure n) ∧
      ∀ (r ε δ : ℝ),
      (∀ σ : State (Occupation (Fin n)), traceDist σ.coefficients (vacuum n) ≤ ENNReal.ofReal r →
        Succeeds S σ.coefficients (fun x => infid σ.coefficients (est x).coefficients ≤ optG σ + ε) δ) →
      ∀ ρ : State (Occupation (Fin n)), traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal r →
        Succeeds T ρ.coefficients (fun x => infid ρ.coefficients (out x).coefficients ≤ optG ρ + ε) δ := by sorry
