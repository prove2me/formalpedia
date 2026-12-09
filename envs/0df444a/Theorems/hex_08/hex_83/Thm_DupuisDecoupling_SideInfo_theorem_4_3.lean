-- Prove2me | Theorems.hex_08.hex_83.Thm_DupuisDecoupling_SideInfo_theorem_4_3
-- name    : DupuisDecoupling.SideInfo.theorem_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:33.902249+00:00
-- url     : https://prove2.me/theorems/08833ee3-8213-5855-a1b2-e3127567ba01
-- title:
--   Theorem 4.3 — one-shot coding with side information at the transmitter
-- statement:
--   Let $\psi^{ABR}$ be a pure state, $(\mathcal N^{A'S\to C},|\phi\rangle^{SS'})$ a channel with side information at the transmitter with Stinespring dilation $U_{\mathcal N}^{A'S\to CE}$, and $\omega^{A''CED}=U_{\mathcal N}\cdot\sigma^{A''A'SD}$, where $\sigma$ is any pure state with $\sigma^S=\phi^S$; let $\varepsilon>0$. Then there are CPTP maps $\mathcal E^{AS'\to A'}$ and $\mathcal D^{CB\to AB}$ with
--   $$\big\|(\mathcal D\circ\mathcal N\circ\mathcal E)(\psi^{ABR}\otimes\phi^{SS'})^{ABR}-\psi^{ABR}\big\|_1\le2\sqrt{2\sqrt{\delta_1}+\delta_2},$$
--   $$\delta_1=3\times2^{\frac12H^\varepsilon_{\max}(A)_\psi-\frac12H^\varepsilon_2(A''|S)_\sigma}+24\varepsilon,\qquad \delta_2=3\times2^{-\frac12H^\varepsilon_2(A''|ED)_\omega-\frac12H^\varepsilon_2(A|R)_\psi}+24\varepsilon.$$
--   All systems have arbitrary finite dimension.
--
--   Differences from the source:
--   - reading: the channel N^{A′S→C} is a "superoperator" (p. 57), called a "channel with side-information" in the theorem → N is a CPTP linear map (hypothesis IsCPTP N); reason: the theorem calls (N, φ) a channel with side information at the transmitter, and a channel is a trace-preserving superoperator (p. 8); §4.2 (p. 57) calls the pair a quantum channel; the brief records CPTP as a standing assumption
--   - reading: ε is not quantified in Theorem 4.3 → 0 < ε; reason: the δ₁, δ₂ of Theorem 4.3 come from Theorem 3.8 (p. 42, "let ε > 0"), which the proof applies twice (pp. 61–62)
--   - encoding: smooth entropies as max/min over 𝔅(ρ, ε), 2^x, and real δ₁, δ₂ → EReal-valued sup/inf, LeftoverQKD.twoPow (2^{−∞} = 0, 2^{+∞} = ∞), bound compared in ℝ≥0∞; reason: Lean convention; on the states of the theorem the exponents are never ⊤ − ⊤ or ⊥ + ⊤ (H^ε_max < +∞, H^ε_2 > −∞), finite instances are unchanged, and an infinite δ makes the bound trivially true as on the page
--   - encoding: H_max(A)_ψ = −H_min(A|C) for "the" purification (Definition 2.12) → the canonical purification ψ(i, j) = (√ρ)_{ij}; reason: the value is independent of the purification (p. 18)
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Theorem 4.3, p. 59

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic
import Definitions.hex_8c.hex_8f.Def_DupuisDecoupling_SideInfo_Basic
import Definitions.hex_1c.hex_bb.Def_DupuisDecoupling_SideInfo_OneShot

open scoped ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.SideInfo

/-- **Theorem 4.3** (one-shot coding with side information at the transmitter), Dupuis,
arXiv:1004.1641v1, p. 59. Let `ψ^{ABR}` be a pure state, `(N^{A′S→C}, |φ⟩^{SS′})` a channel with
side information at the transmitter with Stinespring dilation `U_N^{A′S→CE}`, and
`ω^{A″CED} = U_N · σ^{A″A′SD}` with `σ` any pure state with `σ^S = φ^S`. Then there are CPTP maps
`E^{AS′→A′}` and `D^{CB→AB}` with
`‖(D ∘ N ∘ E)(ψ^{ABR} ⊗ φ^{SS′})^{ABR} − ψ^{ABR}‖₁ ⩽ 2 √(2 √δ₁ + δ₂)`, where
`δ₁ = 3 × 2^{½ H^ε_max(A)_ψ − ½ H^ε_2(A″|S)_σ} + 24ε` and
`δ₂ = 3 × 2^{−½ H^ε_2(A″|ED)_ω − ½ H^ε_2(A|R)_ψ} + 24ε`.

The entropies are `EReal`-valued, `2^x` is `LeftoverQKD.twoPow` (`2^{±∞} ∈ {∞, 0}`), and the
bound is compared in `ℝ≥0∞`. -/
theorem theorem_4_3 {A B R A' S S' C E A'' D : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]
    [Fintype A'] [DecidableEq A'] [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
    [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E] [Fintype A''] [DecidableEq A'']
    [Fintype D] [DecidableEq D]
    (ψ : (A × B) × R → ℂ) (hψ : IsUnitVector ψ)
    (N : Matrix (A' × S) (A' × S) ℂ →ₗ[ℂ] Matrix C C ℂ) (hN : IsCPTP N)
    (φ : S × S' → ℂ) (hφ : IsUnitVector φ)
    (U : Matrix (C × E) (A' × S) ℂ) (hU : IsStinespringDilation U N)
    (σ : A'' × ((A' × S) × D) → ℂ) (hσ : IsUnitVector σ)
    (hσS : pmarg (fun p : A'' × ((A' × S) × D) => p.2.1.2)
        (fun p : A'' × ((A' × S) × D) => (p.1, p.2.1.1, p.2.2)) (DupuisDecoupling.Decoupling.proj σ) =
      QFairEx.ptraceRight (DupuisDecoupling.Decoupling.proj φ))
    (ε : ℝ) (hε : 0 < ε) :
    let ω := dilateVec U σ
    let δ₁ : ℝ≥0∞ :=
      3 * LeftoverQKD.twoPow
          (((1 / 2 : ℝ) : EReal) *
              smoothHmax ε (pmarg (fun p : (A × B) × R => p.1.1)
                (fun p : (A × B) × R => (p.1.2, p.2)) (DupuisDecoupling.Decoupling.proj ψ)) -
            ((1 / 2 : ℝ) : EReal) *
              smoothH2 ε (pmarg (fun p : A'' × ((A' × S) × D) => (p.1, p.2.1.2))
                (fun p : A'' × ((A' × S) × D) => (p.2.1.1, p.2.2)) (DupuisDecoupling.Decoupling.proj σ))) +
        ENNReal.ofReal (24 * ε)
    let δ₂ : ℝ≥0∞ :=
      3 * LeftoverQKD.twoPow
          (-(((1 / 2 : ℝ) : EReal) *
              smoothH2 ε (pmarg (fun p : A'' × ((C × E) × D) => (p.1, (p.2.1.2, p.2.2)))
                (fun p : A'' × ((C × E) × D) => p.2.1.1) (DupuisDecoupling.Decoupling.proj ω))) -
            ((1 / 2 : ℝ) : EReal) *
              smoothH2 ε (pmarg (fun p : (A × B) × R => (p.1.1, p.2))
                (fun p : (A × B) × R => p.1.2) (DupuisDecoupling.Decoupling.proj ψ))) +
        ENNReal.ofReal (24 * ε)
    ∃ (Enc : Matrix (A × S') (A × S') ℂ →ₗ[ℂ] Matrix A' A' ℂ)
      (Dec : Matrix (C × B) (C × B) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ),
      IsCPTP Enc ∧ IsCPTP Dec ∧
        ENNReal.ofReal (WildeQIT.traceNorm (oneShotOutput Enc N Dec ψ φ - DupuisDecoupling.Decoupling.proj ψ)) ≤
          2 * (2 * δ₁ ^ (1 / 2 : ℝ) + δ₂) ^ (1 / 2 : ℝ) := by sorry

end DupuisDecoupling.SideInfo
