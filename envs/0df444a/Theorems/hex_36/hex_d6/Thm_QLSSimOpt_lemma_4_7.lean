-- Prove2me | Theorems.hex_36.hex_d6.Thm_QLSSimOpt_lemma_4_7
-- name    : QLSSimOpt.lemma_4_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:13.817461+00:00
-- url     : https://prove2.me/theorems/36d60eef-1339-5696-b558-b626407ec873
-- title:
--   Lemma 4.7 — with U = −R_eR_P and r = (κ−16ŝ)/(κ+16ŝ): overlap with Pe/‖Pe‖ ≥ absolute constant, catalyst in span_ℝ{Pe,(I−P)e} of norm² O(κ/ŝ)
-- statement:
--   There are absolute constants $c>0$ and $C$ such that for every orthogonal projector $P$ and unit vector $e$ on a finite-dimensional space and all reals $\kappa\ge2$, $1\le s\le\kappa$, $3s/8\le\hat s\le5s/2$ with $s^2/(2\kappa^2)\le\|Pe\|^2\le\min\{s^2/\kappa^2,1/2\}$, setting $U=-(2|e\rangle\langle e|-I)(2P-I)$ and $r=(\kappa-16\hat s)/(\kappa+16\hat s)$ (21), $\psi=(U-rI)(I-rU)^{-1}e$ and $q=\sqrt{1-r^2}(I-rU)^{-1}e$: $r\in(-1,1)$; $\langle Pe/\|Pe\|,\psi\rangle$ is real and at least $c$; $q=xPe+y(I-P)e$ for some reals $x,y$; and $\|q\|^2\le C\kappa/\hat s$.
--
--   Differences from the source:
--   - reading: O(·) / Ω(·) bounds and "absolute constant" → one absolute constant (C > 0, or c > 0 for Ω) chosen before every parameter and before the instance; reason: standard absolute-constant reading of the asymptotic notation (pp. 6-33); never a per-parameter constant
--   - encoding: C^d, H_GD, finite-dimensional Hilbert spaces → vectors and matrices indexed by an arbitrary finite type (`EuclideanSpace ℂ ι`, `Matrix ι ι ℂ`); reason: every finite-dimensional space is such a space and every such type is one; same instances
--   - encoding: "orthogonal projector P" → P² = P and P Hermitian; reason: definition of an orthogonal projector
--   - encoding: "real overlap … bounded below by c" → imaginary part 0 and real part ≥ c; reason: same statement
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Lemma 4.7, p. 16

import Mathlib
import Definitions.hex_b7.hex_6f.Def_QLSSimOpt_Transducer

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Lemma 4.7 (two-reflection overlap and catalyst norm), arXiv:2609.33686v1, pp. 16–17. There are
absolute constants `c > 0` and `C` such that for every orthogonal projector `P`, unit vector `e` and
reals `κ ≥ 2`, `1 ≤ s ≤ κ`, `3s/8 ≤ ŝ ≤ 5s/2` with `s²/(2κ²) ≤ ‖Pe‖² ≤ min{s²/κ², 1/2}`, setting
`U = −(2|e⟩⟨e| − I)(2P − I)` and `r = (κ − 16ŝ)/(κ + 16ŝ)` (21): `r ∈ (−1, 1)`; the transduction output
`ψ = (U − rI)(I − rU)⁻¹e` of `B_r(I ⊕ U)` on `e` has real overlap `⟨Pe/‖Pe‖, ψ⟩ ≥ c`; and its catalyst
`q = √(1−r²)(I − rU)⁻¹e` lies in `span_ℝ{Pe, (I − P)e}` with `‖q‖² ≤ Cκ/ŝ`. -/
theorem lemma_4_7 :
    ∃ c C : ℝ, 0 < c ∧
      ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (P : Matrix γ γ ℂ) (e : EuclideanSpace ℂ γ)
        (κ s ŝ : ℝ),
        P * P = P → P.IsHermitian → ‖e‖ = 1 → 2 ≤ κ → 1 ≤ s → s ≤ κ →
        3 * s / 8 ≤ ŝ → ŝ ≤ 5 * s / 2 →
        s ^ 2 / (2 * κ ^ 2) ≤ ‖act P e‖ ^ 2 → ‖act P e‖ ^ 2 ≤ min (s ^ 2 / κ ^ 2) (1 / 2) →
          -1 < rParam κ ŝ ∧ rParam κ ŝ < 1 ∧
          (inner ℂ (normalizedVec (act P e))
              (prepPsi (rParam κ ŝ) (twoReflU (reflAbout e) P) e)).im = 0 ∧
          c ≤ (inner ℂ (normalizedVec (act P e))
              (prepPsi (rParam κ ŝ) (twoReflU (reflAbout e) P) e)).re ∧
          (∃ x y : ℝ, prepQ (rParam κ ŝ) (twoReflU (reflAbout e) P) e =
            (x : ℂ) • act P e + (y : ℂ) • act (1 - P) e) ∧
          ‖prepQ (rParam κ ŝ) (twoReflU (reflAbout e) P) e‖ ^ 2 ≤ C * κ / ŝ := by sorry

end QLSSimOpt
