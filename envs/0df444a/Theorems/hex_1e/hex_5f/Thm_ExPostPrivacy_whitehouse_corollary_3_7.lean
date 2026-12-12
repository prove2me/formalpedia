-- Prove2me | Theorems.hex_1e.hex_5f.Thm_ExPostPrivacy_whitehouse_corollary_3_7
-- name    : ExPostPrivacy.whitehouse_corollary_3_7
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:58:15.150655+00:00
-- url     : https://prove2.me/theorems/1e5f5268-51f8-579f-afae-eca96a943cd8
-- title:
--   Whitehouse Corollary 3.7 — Stopping and chosen privacy levels
-- statement:
--   A measurable nonnegative boundary $\psi$ with simultaneous crossing probability at most $\beta$ gives the same bound at the stop and an ex-post certificate of cost $\psi(T_N)$. Any measurable levels $E_n$ satisfying $\psi(T_n)\le E_n$ give the corresponding certificate at $N$.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Corollary 3.7, p. 7, feasible inverse convention

import Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem whitehouse_corollary_3_7 {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Vec d) (μ : Measure Ω) (hB : VectorBM B μ) (T : Clock d)
    (s : Stop d) (ψ : ℝ → ℝ) (hψ : Measurable ψ) (hp : ∀ t, 0 < t → 0 ≤ ψ t)
    (β : ℝ) (hb : 0 ≤ β) {X : Type} (adj : X → X → Prop) (f : X → Vec d)
    (h : ∀ x x', adj x x' →
      Boundary T (sequenceLaw T B μ (f x)) (sequenceLaw T B μ (f x')) ψ β) :
    let M := fun x => stopped T B μ s (f x)
    (∀ x x', adj x x' → M x {y | (M x').rnDeriv (M x) y ≤
      ENNReal.ofReal (Real.exp (-ψ (whenSeen T y)))} ≤ ENNReal.ofReal β) ∧
    Certified adj M (fun y => ψ (whenSeen T y)) β ∧
    ∀ E : ℕ → Trace d → ℝ, (∀ n, Measurable (E n)) →
      (∀ n y, ψ (T.time n y) ≤ E n y) → Certified adj M (fun y => E y.1 y.2) β := by sorry

end ExPostPrivacy
