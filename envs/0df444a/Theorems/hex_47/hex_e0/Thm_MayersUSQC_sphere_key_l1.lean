-- Prove2me | Theorems.hex_47.hex_e0.Thm_MayersUSQC_sphere_key_l1
-- name    : MayersUSQC.sphere_key_l1
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T19:01:32.347051+00:00
-- url     : https://prove2.me/theorems/47e0ad5b-2645-5992-8b2b-9e9df31f5297
-- title:
--   Lemma 7 — Total absolute deviation from a common compressed key weight
-- statement:
--   Fix an admissible Eve–Bob measurement family in Mayers’s modified protocol, with $\delta,\epsilon>0$ and $0<p_T\le 1$. Write $p(v,k)$ for the joint view and key law. Suppose $p(v)>0$, the view satisfies the small sphere property of precision $\gamma>0$ at radius $d=d_+(\epsilon)$, and every row combination with a nonzero coefficient vector on the key rows has weight at least $2d$.
--
--   Show that there is a real number $c$ depending on the view alone with
--
--   $$\sum_{k\in\{0,1\}^{m(v)}}|p(v,k)-c|\le (2\sqrt\gamma+\gamma)p(v).$$
--
--   The intended common weight is obtained by compressing the measurement effect to the subspace of distance strictly below $d$. On this subspace the code distance gives key independence. Let $b_k$ denote the joint weight with the effect compressed to the complementary subspace. The small sphere hypothesis bounds $\sum_k b_k$ by $\gamma p(v)$. Expand the first compression and use Cauchy–Schwarz to bound each difference by $2\sqrt{p(v,k)b_k}+b_k$, then sum. This formulation allows arbitrary positive measurement effects and uses the original radius throughout.
-- source:
--   Dominic Mayers, Unconditional Security in Quantum Cryptography, https://arxiv.org/abs/quant-ph/9802025, J. ACM 48(3), proof of Lemma 7, pp. 389–391, equations (34)–(36) and the ensuing error estimate.

import Mathlib
import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified

namespace MayersUSQC

theorem sphere_key_l1 (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT)
    (hpT1 : P.pT ≤ 1) (hε : 0 < P.ε) (rule : CodeRule N) {J : Type} [Fintype J]
    (A : EveBobAttack N rule J) (γ : ℝ) (hγ : 0 < γ) (v : ModView N rule J)
    (hv : 0 < probView (modLaw P rule A) v)
    (hs : SmallSphere P rule A γ (dPlus P P.ε v.1.1.toPub) v)
    (hd : dWGe (rule.F v.1.1.toPub) v.1.2.2 (2 * (dPlus P P.ε v.1.1.toPub : ℝ))) :
    ∃ c : ℝ, (∑ k : Bits (modLen rule v), |modLaw P rule A ⟨v,k⟩ - c|) ≤
      (2 * Real.sqrt γ + γ) * probView (modLaw P rule A) v := by sorry

end MayersUSQC
