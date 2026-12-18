-- Prove2me | Theorems.hex_2f.hex_00.Thm_HaagEntropic_eq_20
-- name    : HaagEntropic.eq_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:34:00.503556+00:00
-- url     : https://prove2.me/theorems/2f007ed4-f95d-5d50-86e0-f84a674f9c3f
-- title:
--   Eq. (20) — $\lim_n(S_{n+m}-S_{n-m})=2ms$ for translation-invariant states
-- statement:
--   For every translation-invariant state $\omega$ on $A_{\mathbb Z}$ the entropy density $s=\lim_nS_n/n$ exists (Eq. (17)), and for every $m$
--   $$\lim_{n\to\infty}(S_{n+m}-S_{n-m})=2ms.$$
--
--   Differences from the source:
--   - generalization: local dimension d ≥ 2 (opening of Section 2, p. 4) → any d; reason: for d = 1 the algebra is ℂ and the statement holds trivially, for d = 0 there is no state; specializes to d ≥ 2
--   - encoding: states on the quasi-local C*-algebra ⊗_Λ M_d(ℂ) and its GNS representation → compatible families of states on the local matrix algebras A_S (S finite) and compatible unital *-representations; M_X = bicommutant of ⋃_{S ⊆ X finite} π(A_S); reason: a state / representation of the norm closure is determined by, and determines, such a compatible family; bicommutants ignore norm closure
--   - encoding: S(X)_ω := S(M_X)_Ω for a finite region X → von Neumann entropy (natural log) of the density matrix of ω restricted to A_X; reason: π restricted to the simple algebra A_X is a faithful representation onto M_X and ω_X = ⟨Ω, π(·) Ω⟩; same value
--   - encoding: s := lim S_n/n (existence quoted from [64], p. 7) → ∃ s with S_n/n → s and the limit 2ms; reason: the paper asserts the existence of s for every translation-invariant state; stating it as a conjunct names s without a junk value
-- source:
--   arXiv:2609.13550v2, Eq. (20), p. 8 (PDF page 8)

import Mathlib
import Definitions.hex_18.hex_c8.Def_HaagEntropic_Spin
import Definitions.hex_7e.hex_9c.Def_HaagEntropic_Chain

/-!
Eq. (20) of Liu and van Luijk, arXiv:2609.13550v2, p. 8.
-/

namespace HaagEntropic

open Filter Topology

/-- Eq. (20) (p. 8): for every translation-invariant state `ω` on `A_ℤ`, the entropy density
`s = lim_n S_n / n` exists and `lim_{n → ∞} (S_{n+m} − S_{n−m}) = 2 m s` for every `m`. -/
theorem eq_20 {d : ℕ} (ω : QLState ℤ d) (hti : IsTranslationInvariant ω) :
    ∃ s : ℝ, Tendsto (fun n : ℕ => chainEntropy ω n / n) atTop (𝓝 s) ∧
      ∀ m : ℕ, Tendsto (fun n : ℕ => chainEntropy ω (n + m) - chainEntropy ω (n - m)) atTop
        (𝓝 (2 * m * s)) := by sorry

end HaagEntropic
