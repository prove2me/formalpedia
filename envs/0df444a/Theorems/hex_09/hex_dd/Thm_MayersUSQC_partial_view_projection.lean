-- Prove2me | Theorems.hex_09.hex_dd.Thm_MayersUSQC_partial_view_projection
-- name    : MayersUSQC.partial_view_projection
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T18:40:39.32888+00:00
-- url     : https://prove2.me/theorems/09ddf53e-f5da-59cf-a0bd-6eca09fcf439
-- title:
--   Lemma 6 — Projected trace comparison at a fixed partial view
-- statement:
--   In the modified protocol fix the basis string $\tilde b$, the detector outcome $h$, the indicator $t$ of the test set $R$, and the agreement mask $z_i=\mathbf 1_{\{a_i=b_i\}}$, where $b$ is obtained by flipping $\tilde b$ outside $R$. This fixes Alice's bases $a$. Let $D$ be the detected positions with $z_i=1$, $T=D\cap R$ and $E=D\setminus R$.
--
--   For any finite set $S$ of positive-probability final views with these fixed data that pass the test and satisfy $|D|\ge n_\Omega^{\min}$, prove
--   $$\sum_{v\in S}\operatorname{Re}\operatorname{Tr}(M_v Q_v R_v Q_v)
--   \le 2^{-3N}w(t)\sum_{x\in B}
--   \operatorname{Re}\langle\Psi(x,\tilde b)|M_{h\mid\tilde b}|\Psi(x,\tilde b)\rangle.$$
--   Here $M_v$ is the final measurement effect, $M_{h\mid\tilde b}$ is the first marginal, $R_v$ is the unnormalized conditional state, and $Q_v$ projects onto outcomes with at least $d_+(\varepsilon)$ errors on $E$. The test mask has weight $w(t)=p_T^{|R|}(1-p_T)^{N-|R|}$. The set $B$ consists of all binary strings $x$ satisfying
--   $$|D|\ge n_\Omega^{\min},\qquad d_T(x,h)<\delta p_T|D|,\qquad
--   d_E(x,h)\ge(\delta+\varepsilon)(1-p_T)|D|.$$
--
--   This is the fixed partial view comparison in the proof of Lemma 6, expressed using the agreement mask in place of $a$. The inequality permits retaining only a subset of the contributing final views. The right side includes the prior of this partial choice of bases and test mask, with the uniform input weight included in $2^{-3N}$.
-- source:
--   Dominic Mayers, Unconditional Security in Quantum Cryptography, https://arxiv.org/abs/quant-ph/9802025, J. ACM 48(3), proof of Lemma 6, pp. 386–387, the partial view z in equations (29)–(30) and the subsequent removal of the test projection.

import Mathlib
import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling

namespace MayersUSQC

open Classical Matrix in
theorem partial_view_projection (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT)
    (hpT1 : P.pT ≤ 1) (hε : 0 < P.ε) (rule : CodeRule N) {J : Type} [Fintype J]
    (A : EveBobAttack N rule J) (bt z t : Fin N → Bool) (h : Outcome N)
    (S : Finset (ModView N rule J))
    (hs : ∀ v ∈ S, 0 < probView (modLaw P rule A) v ∧ PT P v.1.1.toPub ∧
      P.nOmin ≤ v.1.1.toPub.nOmega)
    (hfix : ∀ v ∈ S, v.1.1.bt = bt ∧
      (fun i => decide (v.1.1.a i = flipOutside v.1.1.bt v.1.1.R i)) = z ∧
      (fun i => decide (i ∈ v.1.1.R)) = t ∧ v.1.1.h = h) :
    let D := (detectedSet h).filter (fun i => z i = true)
    let T := D.filter (fun i => t i = true)
    let E := D.filter (fun i => t i = false)
    (∑ v ∈ S, let q := v.1.1
              let Q := piZero q.toPub.keySet q.bt q.h (dPlus P P.ε q.toPub)
              (trace (A.M v.1 v.2 * Q * rhoCQMod P rule v * Q)).re) ≤
      ((2 : ℝ) ^ (3*N))⁻¹ * (∏ i, if t i then P.pT else 1-P.pT) *
        ∑ x : Fin N → ZMod 2,
          if P.nOmin ≤ D.card ∧ (distOn T x h : ℝ) < P.δ * P.pT * D.card ∧
            ¬ ((distOn E x h : ℝ) < (P.δ + P.ε) * (1-P.pT) * D.card)
          then (expectation (bb84 x bt) (A.Mh bt h)).re else 0 := by sorry

end MayersUSQC
