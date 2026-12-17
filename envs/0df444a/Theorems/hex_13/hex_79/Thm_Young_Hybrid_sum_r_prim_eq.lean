-- Prove2me | Theorems.hex_13.hex_79.Thm_Young_Hybrid_sum_r_prim_eq
-- name    : Young.Hybrid.sum_r_prim_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:45.013232+00:00
-- url     : https://prove2.me/theorems/1379549d-1e53-5349-9176-5e6e1d32bb95
-- title:
--   The detected r-sum after the primitive reduction
-- statement:
--   **The detected $r$-sum after the primitive reduction.** For $m_2 < m_1$, $D = m_1 - m_2$, $d \mid  g$, $K = kg$, $M = m_1m_2$ and $B \ge  4D/(kQ)$, with $a = D/(k r_0 c Q)$ for $c = cond(\chi *)$: $\sum _{r \le  B} \varphi (dkr)^{-1} \sum _{\chi  mod dkr} \chi (m_1)\bar \chi (m_2) W(r) = \sum _{r_0 \le  B, K-smooth} \sum _{\chi *, (c, KM) = 1} 1[dkr_0] \chi *(m_1)\bar \chi *(m_2) (Qk/(4a))/\varphi (c) \sum _s zCoef_{c,KM}(s) w^♯(s/(2a))$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SInftyPrim`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInftyPrim.lean#L223-L305

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset ArithmeticFunction
open scoped ComplexConjugate
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.sum_r_prim_eq (w : YWeight) {Q : ℝ} (hQ : 0 < Q) {d k g B m₁ m₂ : ℕ} (hd : d ∣ g)
    (hg : g ≠ 0) (hk : k ≠ 0) (hm : m₂ < m₁)
    (hB : 4 * ((m₁ - m₂ : ℕ) : ℝ) / (k * Q) ≤ B) :
    ∑ r ∈ Icc 1 B, ((d * k * r).totient : ℂ)⁻¹ *
        (∑ χ : DirichletCharacter ℂ (d * k * r), χ m₁ * conj (χ m₂)) *
        wInf w Q ((m₁ - m₂ : ℕ) : ℝ) k r =
      ∑ r₀ ∈ Icc 1 B, ∑ x ∈ allPrim B,
        if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ Nat.Coprime x.1 (k * g * (m₁ * m₂)) then
          indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) *
            (((Q * k / (4 * (((m₁ - m₂ : ℕ) : ℝ) / (k * r₀ * x.1 * Q))) : ℝ) : ℂ) /
              (x.1.totient : ℂ) *
              ∑' s : ℕ, zCoef x.1 (k * g * (m₁ * m₂)) s *
                (wDual w).w (s / (2 * (((m₁ - m₂ : ℕ) : ℝ) / (k * r₀ * x.1 * Q)))))
        else 0 := by sorry
