-- Prove2me | Theorems.hex_17.hex_39.Thm_AmortChanDiv_theorem_27
-- name    : AmortChanDiv.theorem_27
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:28.44649+00:00
-- url     : https://prove2.me/theorems/1739d1c6-0f59-51fb-9a80-49399cd66aaa
-- title:
--   Theorem 27 — strong converse exponent for classical-quantum channels (corrected: support premise $\operatorname{supp}\nu^x\subseteq\operatorname{supp}\mu^x$)
-- statement:
--   For classical-quantum channels (164)-(165) with $\operatorname{supp}\nu^x\subseteq\operatorname{supp}\mu^x$ for every $x$, and every $r>0$: $H(r,N,M)=\lim_nH_n(r,N,M)$ exists and equals $\sup_{\alpha>1}\frac{\alpha-1}\alpha(r-\max_x\widetilde D_\alpha(\nu^x\|\mu^x))$ (197).
--
--   Differences from the source:
--   - correction: no hypothesis beyond cq channels → hypothesis hsupp : ∀ x, supp ν^x ⊆ supp μ^x (SuppLE); reason: the proof (p. 35) invokes "the assumption that the support condition supp(ν^x_B) ⊆ supp(μ^x_B) holds for all x", absent from the statement; without it, for an x₀ with supp ν^{x₀} ⊄ supp μ^{x₀}, D̃_α(ν^{x₀}‖μ^{x₀}) = +∞ for every α > 1, the printed right side is −∞, while H_n(r) ≥ 0 for every n (excluded case and counterexample in DISPROOF.md)
--   - encoding: ζ(…) := lim_{n→∞} ζ_n(…), the limit asserted to exist → Tendsto (fun n => …) atTop (𝓝 value) in EReal; reason: asserts existence and value of the limit at once; +∞ included
--   - encoding: classical-quantum channels (164)-(165) with states ν^x, μ^x and orthonormal basis {|x⟩} → cqChannel ν, cqChannel μ : MatrixMap x b ℂ for families ν, μ of density matrices on a nonempty finite type x; reason: computational basis of ℂ^X; the same channels
--   - encoding: max_x over the finite alphabet X → ⨆ x over a nonempty finite type; reason: a supremum of finitely many values is their maximum
--   - encoding: adaptive strategies {Q, A} of Section III.A with n uses → published RegChannelRenyi.AdaptiveStrategy a b n (memory ℂ^{dim i + 1} of any dimension, CPTP interleaving maps, common initial state, final test 0 ≤ Q ≤ I), uses indexed 0, …, n−1; reason: same strategies up to relabelling
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Theorem 27, p. 33

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences
import Definitions.hex_cd.hex_cc.Def_AmortChanDiv_Discrimination

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Theorem 27** (strong converse exponent for classical-quantum channels, p. 33; corrected:
support premise). If `supp ν^x ⊆ supp μ^x` for every `x`, then for `r > 0`,
`H(r,N,M) = lim_n H_n(r,N,M) = sup_{α>1} ((α−1)/α)(r − max_x D̃_α(ν^x‖μ^x))` (197). -/
theorem theorem_27 {x : Type} [Fintype x] [DecidableEq x] [Nonempty x]
    (ν μ : x → Matrix b b ℂ) (hν : ∀ i, IsDensity (ν i)) (hμ : ∀ i, IsDensity (μ i))
    (hsupp : ∀ i, SuppLE (ν i) (μ i)) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n => hanN r n (cqChannel ν) (cqChannel μ)) atTop
      (𝓝 (⨆ (α : ℝ) (_ : 1 < α),
        (((α - 1) / α : ℝ) : EReal) * ((r : EReal) - ⨆ i, sandwiched α (ν i) (μ i)))) := by sorry

end AmortChanDiv
