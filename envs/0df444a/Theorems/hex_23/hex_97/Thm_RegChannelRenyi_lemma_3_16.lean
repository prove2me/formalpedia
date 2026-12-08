-- Prove2me | Theorems.hex_23.hex_97.Thm_RegChannelRenyi_lemma_3_16
-- name    : RegChannelRenyi.lemma_3_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:41.230382+00:00
-- url     : https://prove2.me/theorems/23978abb-6ede-5226-a069-2210f3a7c8ea
-- title:
--   Lemma 3.16: near-optimal confined pure witnesses, q_s(T,ρ_s) ≥ nC_s(E,F) + (1/s)log(1 − d_s) with n = ⌈ε/s⌉
-- statement:
--   Let $E,F\in\mathrm{CPTP}(A,B)$ with $J_E\ll J_F$ (the standing assumption of p. 3, i.e. $D_{\max}(E\|F)<\infty$) and $\varepsilon>0$; set $L=\varepsilon/s$ and $n=\lceil L\rceil$. Then there are $s_0>0$ and numbers $d_s$ with $d_s\in[0,1)$ for $s\in(0,s_0)$ and $d_s\to0$ as $s\downarrow0$, such that for every $s\in(0,s_0)$ there are a finite reference $R$, a positive definite test $T$ on $R\otimes B^{\otimes n}$ and a pure state $\rho_s$ on $R\otimes A^{\otimes n}$ confined to width $L$ for $\log(F^*_R)^{\otimes n}(T)$ with $q_s(T,\rho_s)\ge nC_s(E,F)+\frac1s\log(1-d_s)$ (121), $q_s$ for $(E^{\otimes n},F^{\otimes n})$.
--
--   Differences from the source:
--   - reading: standing assumption 'we assume without loss of generality that J_E ≪ J_F' (p. 3) → hypothesis D_max(J_E‖J_F) < +∞; reason: the lemma is invoked only under it (proof of Lemma 3.3, p. 14); without it C_s = +∞ and (121) cannot hold
--   - reading: q_s(T, ρ_s) with n C_s(E,F) and (F*_R)^{⊗n} → q_s of the pair (E^{⊗n}, F^{⊗n}); reason: as in Corollary 3.12; the statement leaves the pair implicit
--   - reading: 'for sufficiently small s, there are d_s ∈ [0,1) with d_s → 0 as s ↓ 0' → ∃ s₀ > 0, ∃ d : ℝ → ℝ with d s ∈ [0,1) on (0, s₀), d → 0 along s ↓ 0, and the witnesses for every s ∈ (0, s₀); reason: d is chosen before s; R, T, ρ_s depend on s
--   - encoding: A a (nonzero) Hilbert space with S(A) ≠ ∅ → [Nonempty a]; reason: excludes only dim A = 0, where S(RA) is empty and the statement is degenerate
--   - encoding: values in [−∞, +∞] → EReal (+∞ = ⊤); reason: Lean convention; same values
--   - encoding: suprema over finite reference systems R of unrestricted dimension and pure inputs |ψ⟩_RA → R = ℂ^{k+1} for k : ℕ and unit vectors ψ on Fin (k+1) × a; reason: every finite-dimensional R is isomorphic to some ℂ^{k+1}; R = 0 contributes nothing
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Lemma 3.16, p. 13

import Mathlib
import Definitions.hex_2c.hex_8d.Def_RegChannelRenyi_Variational

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

namespace RegChannelRenyi

/-- Lemma 3.16 (arXiv:2609.29885v1, p. 13), under the standing assumption `J_E ≪ J_F`
(`D_max(E‖F) < ∞`, p. 3): for `E, F ∈ CPTP(A,B)` and `ε > 0`, with `L = ε/s` and `n = ⌈L⌉`, for
sufficiently small `s` there are `d_s ∈ [0,1)` with `d_s → 0` as `s ↓ 0` such that there are a
finite reference `R`, a test `T > 0` and a pure state `ρ_s` confined to width `L` for
`log (F*_R)^{⊗n}(T)` with `q_s(T,ρ_s) ≥ n C_s(E,F) + (1/s) log(1 − d_s)` (121), `q_s` for
`(E^{⊗n}, F^{⊗n})`. -/
theorem lemma_3_16 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a]
    (E F : MatrixMap a b ℂ) (hE : IsCPTP E) (hF : IsCPTP F) (hfin : channelDmax E F < ⊤)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∃ ds : ℝ → ℝ,
      (∀ s ∈ Set.Ioo 0 s₀, 0 ≤ ds s ∧ ds s < 1) ∧ Tendsto ds (𝓝[>] 0) (𝓝 0) ∧
      ∀ s ∈ Set.Ioo 0 s₀,
        ∃ (k : ℕ) (T : Matrix (Fin (k + 1) × (Fin ⌈ε / s⌉₊ → b))
            (Fin (k + 1) × (Fin ⌈ε / s⌉₊ → b)) ℂ) (ψ : Fin (k + 1) × (Fin ⌈ε / s⌉₊ → a) → ℂ),
          T.PosDef ∧ IsUnitVec ψ ∧
          IsConfined (pureState ψ)
            (mlog (adjointMap (idTensor (Fin (k + 1)) (tensorPow F ⌈ε / s⌉₊)) T)) (ε / s) ∧
          ((⌈ε / s⌉₊ : ℝ) : EReal) * Cvar E F s + (((1 / s) * Real.log (1 - ds s) : ℝ) : EReal) ≤
            ((qfun (tensorPow E ⌈ε / s⌉₊) (tensorPow F ⌈ε / s⌉₊) s T (pureState ψ) : ℝ) :
              EReal) := by sorry

end RegChannelRenyi
