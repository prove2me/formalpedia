-- Prove2me | Theorems.hex_44.hex_d4.Thm_RandQLDPCGV_lemma_3_5
-- name    : RandQLDPCGV.lemma_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:57.953667+00:00
-- url     : https://prove2.me/theorems/44d4e002-4b02-5ac6-b5cd-86994c7265f7
-- title:
--   Lemma 3.5 — degeneracy implies the pointwise bound (2) and the GV distance
-- statement:
--   Fix a prime $p$ and a rate $R\in(0,1)$. There is a function $\gamma_0(\varepsilon)>0$ ($\varepsilon>0$) such that for every $\gamma>0$ there are $\eta,\zeta\in(0,1)$, thresholds $n_0,m_0$ and $c>0$ with the following property. Let $n\ge n_0$, $m\ge m_0$ with $Rn\in\mathbb N$, and let $L_{\rm out}\le\mathbb F_p^{2mn}$ be an $[[n,Rn,d]]_{p^m}$ stabilizer code that is $\eta$-degenerate below $d_0=\lceil(1-\zeta)(1-R)n/2\rceil$ (in particular $d_0\le d$). Then under Random Model 1:
--
--   1. every $L_{\rm con}=\Phi(L_{\rm out})$ is an $[[mn,Rmn]]_p$ code;
--   2. for every nonzero $z\in\mathbb F_p^{2mn}$,
--   $$\Pr_\Phi\big[z\in L_{\rm con}^{\perp_{\rm sym}}\setminus L_{\rm con}\big]\le p^{-mn(1-R-\gamma)};\qquad(2)$$
--   3. for every $\varepsilon>0$ with $\gamma\le\gamma_0(\varepsilon)$, with probability at least $1-e^{-cn}$ the code has relative distance at least $\delta_{\rm GV}(p,R)-\varepsilon$.
--
--   This reduces the GV-type behaviour of the random concatenation to a degeneracy property of the outer code.
--
--   Differences from the source:
--   - reading: "for any R, γ > 0" → R ∈ (0,1), γ > 0; reason: R is a rate; Lemma 3.5 is applied at rates in (0,1)
--   - reading: d_0 = (1 − ζ)(1 − R)n/2 (not an integer in general) → d_0 = ⌈(1 − ζ)(1 − R)n/2⌉, with 1 ≤ d_0 ≤ d as Definition 3.4 requires; reason: Definition 3.4 needs an integer d_0; the proof only uses d_0 ≥ (1 − ζ)(1 − R)n/2
--   - reading: "for large enough n, m"; "choosing γ sufficiently small" → ∃ n_0, m_0 (after γ) with ∀ n ≥ n_0, m ≥ m_0; ∃ γ_0(ε) > 0 with γ ≤ γ_0(ε); reason: standard reading of the asymptotic notation
--   - generalization: "with probability at least 1 − exp(−Ω_ε(n))" (a constant depending on ε) → one c > 0 chosen after γ and before ε, valid for every ε > 0 with γ ≤ γ_0(ε), probability ≥ 1 − e^{−cn}; reason: the proof bounds the failure probability by p^{−γmn}, so c = γ ln p works for every such ε; a constant independent of ε is in particular a constant depending on ε
--   - reading: δ_GV(R) → δ_GV(p, R) = H_{p²}^{-1}((1 − R)/2); reason: the GV bound of Theorem 1.1 for p-ary codes
--   - encoding: Pr over the random model → uniform probability |{x ∈ S : E(x)}|/|S| over the finite sample space S of the model; reason: all the paper's random choices are uniform over finite sets
--   - encoding: distance d (a minimum, undefined when L^⊥ = L) → d ∈ ℕ∞ with d = ∞ when L^⊥ = L; "distance at least x" as: every v ∈ L^⊥ \ L has weight ≥ x; reason: Lean convention; same instances
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Lemma 3.5, p. 11 (PDF 13)

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat

namespace RandQLDPCGV

/-- Lemma 3.5 (arXiv:2610.02648v1, p. 11): for every rate `R ∈ (0,1)` and `γ > 0` there are
`η, ζ ∈ (0,1)` such that, for all large `n, m`, if `L_out ⩽ F_p^{2mn}` is an `[[n, Rn, d]]_{p^m}`
code that is `η`-degenerate below `d₀ = ⌈(1 − ζ)(1 − R)n/2⌉`, then `{Φ(L_out)}_Φ` (Random Model 1)
is an ensemble of `[[mn, Rmn]]_p` codes with `Pr_Φ[z ∈ L_con^{⊥sym} \ L_con] ≤ p^{−mn(1−R−γ)}` for
every nonzero `z` (Eq. (2)); and for every `ε > 0`, once `γ ≤ γ₀(ε)`, the relative distance is at
least `δ_GV(p, R) − ε` with probability at least `1 − exp(−c n)`. -/
theorem lemma_3_5 {p : ℕ} [Fact p.Prime] (R : ℝ) (hR0 : 0 < R) (hR1 : R < 1) :
    ∃ γ₀ : ℝ → ℝ, (∀ ε > 0, 0 < γ₀ ε) ∧
    ∀ γ > 0, ∃ η ζ : ℝ, 0 < η ∧ η < 1 ∧ 0 < ζ ∧ ζ < 1 ∧ ∃ n₀ m₀ : ℕ, ∃ c > 0,
      ∀ n ≥ n₀, ∀ m ≥ m₀, ∀ k : ℕ, (k : ℝ) = R * n →
      ∀ Lout : Submodule (ZMod p) (QV p (Fin n × Fin m)), IsStabCode Lout k →
      IsDegenerateBelow Lout ⌈(1 - ζ) * (1 - R) * n / 2⌉₊ η →
        (∀ Φ ∈ model1Space p (Fin n) (Fin m), IsIsotropic (model1Code Lout Φ) ∧
          Module.finrank (ZMod p) (model1Code Lout Φ) + m * k = m * n) ∧
        (∀ z : QV p (Fin n × Fin m), z ≠ 0 →
          unifProb (model1Space p (Fin n) (Fin m)) (fun Φ => z ∈ logicals (model1Code Lout Φ)) ≤
            (p : ℝ) ^ (-((m * n : ℕ) : ℝ) * (1 - R - γ))) ∧
        (∀ ε > 0, γ ≤ γ₀ ε →
          1 - Real.exp (-c * n) ≤ unifProb (model1Space p (Fin n) (Fin m))
            (fun Φ => DistAtLeast wt (model1Code Lout Φ) ((deltaGV p R - ε) * (m * n)))) := by sorry

end RandQLDPCGV
