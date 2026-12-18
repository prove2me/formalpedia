-- Prove2me | Theorems.hex_12.hex_e3.Thm_DeFinettiAnyDist_proposition_2
-- name    : DeFinettiAnyDist.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:18.500271+00:00
-- url     : https://prove2.me/theorems/12e3bcbc-3477-5751-9300-7af88ab3aeef
-- title:
--   Proposition 2 — Choi completion inside the almost-iid subspace with cost $(1+\sqrt{\delta_{kr}N_{kr}})^2$
-- statement:
--   **Proposition 2 (Choi completion preserving almost-iid structure).** Let $d_A,d_B\ge1$ and $E\simeq AB$. Fix integers $0\le r\le k$, let $\hat\phi\in\mathcal P_{ABE}(\tau_A)$, and let $\omega^{(k)}$ be a permutation-invariant state on $(ABE)^k$ satisfying $\omega^{(k)}_{A^k}=\tau_A^{\otimes k}$. Define the discarded mass of $\omega^{(k)}$ under almost-iid projection along $\hat\phi$, and a combinatorial factor,
--   $$\delta_{kr}:=\operatorname{Tr}[(\mathbb 1_{(ABE)^k}-P^{(k,r)}_{\hat\phi})\omega^{(k)}],\qquad N_{kr}:=\sum_{j=0}^{\min\{2r,k\}}\binom kj(d_A^2-1)^j.\qquad(143)$$
--   Then there exists a $\binom kr$-almost-iid state $\hat\omega^{(k)}$ along $\hat\phi$ on $(ABE)^k$, satisfying $\hat\omega^{(k)}_{A^k}=\tau_A^{\otimes k}$, such that
--   $$P^{(k,r)}_{\hat\phi}\omega^{(k)}P^{(k,r)}_{\hat\phi}\le(1+\sqrt{\delta_{kr}N_{kr}})^2\hat\omega^{(k)}.\qquad(144)$$
--
--   Differences from the source:
--   - reading: Definition 1 is stated for k ≥ 1 while the result allows k = 0 → `IsAlmostIID` applied at k = 0: the unique zero-site state is almost-iid; reason: boundary convention: the result is stated for 0 ≤ r ≤ k; at k = 0 the only state on the zero-site system is the scalar 1, which `IsAlmostIID` accepts (take ρ_ext = 1, any purification)
--   - encoding: E ≃ AB, ABE → E = Fin d_A × Fin d_B, ABE indexed by Fin d_A × (Fin d_B × (Fin d_A × Fin d_B)) (R = BE); reason: Section 5.2 setup, p. 22
--   - encoding: almost-iid along the pure reference φ̂ → Definition 1 (`IsAlmostIID`) with reference state |φ̂⟩⟨φ̂|; reason: for a pure reference this is equivalent to the simplified form (24), p. 12
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Proposition 2, p. 35

import Mathlib
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_1d.hex_4b.Def_DeFinettiAnyDist_AlmostIID
import Definitions.hex_c7.hex_b0.Def_DeFinettiAnyDist_ChannelSetting

open Matrix
open scoped Kronecker ComplexOrder

namespace DeFinettiAnyDist

/-- **Proposition 2** (Choi completion preserving almost-iid structure; arXiv:2609.40343v1,
Proposition 2, p. 35). Let `A = ℂ^{d_A}`, `B = ℂ^{d_B}`, `E ≃ AB`. Fix integers `0 ≤ r ≤ k`, let
`φ̂ ∈ 𝒫_{ABE}(τ_A)` and let `ω^{(k)}` be a permutation-invariant state on `(ABE)^k` with
`ω^{(k)}_{A^k} = τ_A^{⊗k}`. With `δ_{kr} = Tr[(𝟙 - P^{(k,r)}_φ̂) ω^{(k)}]` and
`N_{kr} = Σ_{j=0}^{min(2r,k)} C(k,j)(d_A² - 1)^j` (143), there is a `(k r)`-almost-iid state `ω̂^{(k)}`
along `φ̂` on `(ABE)^k` with `ω̂^{(k)}_{A^k} = τ_A^{⊗k}` and
`P^{(k,r)}_φ̂ ω^{(k)} P^{(k,r)}_φ̂ ≤ (1 + √(δ_{kr} N_{kr}))² ω̂^{(k)}` (144). -/
theorem proposition_2 (dA dB k r : ℕ) (hdA : 1 ≤ dA) (hdB : 1 ≤ dB) (hrk : r ≤ k)
    (φ : Fin dA × (Fin dB × (Fin dA × Fin dB)) → ℂ) (hφ : IsPurifTau φ)
    (ω : Matrix (Fin k → Fin dA × (Fin dB × (Fin dA × Fin dB)))
      (Fin k → Fin dA × (Fin dB × (Fin dA × Fin dB))) ℂ)
    (hω : IsState ω) (hperm : IsPermInvariant ω) (hmarg : ptraceSitesR ω = tpow k (tau (Fin dA))) :
    ∃ ωhat : Matrix (Fin k → Fin dA × (Fin dB × (Fin dA × Fin dB)))
        (Fin k → Fin dA × (Fin dB × (Fin dA × Fin dB))) ℂ,
      IsAlmostIID k r (proj φ) ωhat ∧ ptraceSitesR ωhat = tpow k (tau (Fin dA)) ∧
      ((((1 + Real.sqrt (deltaMass k r φ ω * (NCoef dA k r : ℝ))) ^ 2 : ℝ) : ℂ) • ωhat -
        almostProj k r φ * ω * almostProj k r φ).PosSemidef := by sorry

end DeFinettiAnyDist
