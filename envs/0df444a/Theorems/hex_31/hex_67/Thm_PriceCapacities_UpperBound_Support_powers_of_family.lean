-- Prove2me | Theorems.hex_31.hex_67.Thm_PriceCapacities_UpperBound_Support_powers_of_family
-- name    : PriceCapacities.UpperBound.Support.powers_of_family
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-27T23:32:21.820314+00:00
-- url     : https://prove2.me/theorems/316774fc-442d-4644-a1c8-619680eed2df
-- title:
--   Section 9 — coreset bound from a family of approximate power costs
-- statement:
--   Fix integer $z\geq2$, an entropy exponent $c\geq0$, and radius and scale constants $R_z,M_z\geq1$. Assume the dyadic Dudley inequality. For a weighted metric input, suppose a nonnegative cost family approximates every distance-to-center power within relative error $\varepsilon/10$, its normalized error vectors have norm at most $R_z$, and at scale $\alpha$ their log covering numbers are at most $B\log^c(2+(T+k)kM_z/(\alpha\varepsilon))/\alpha^2$ for budgets $T\geq1$. If $B\geq k$ and $0<\varepsilon<1/2$, there is a supported capacitated $(k,z)$-coreset $Q$ with $$|Q|\leq K B\varepsilon^{-z}\log^{c+2}(2+B/\varepsilon).$$ The constant is uniform in the input and accuracy.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets. https://github.com/sudarshanshy/capacitated-coresets-upper-bounds/blob/1308e6ff34ce68bed31fb12f40828344a314a5c5/CapacitatedCoresetsUpperBounds/Section9.lean#L85

import Definitions.hex_8e.hex_92.Def_PriceCapacities_UpperBound_SamplingVectors
open CapCoreset

namespace PriceCapacities.UpperBound.Support

theorem powers_of_family (hDudley : DudleyInequality) (z : ℕ) (hz : 2 ≤ z) (c Rz Mz : ℝ)
    (hc : 0 ≤ c) (hRz : 1 ≤ Rz) (hMz : 1 ≤ Mz) :
    ∃ Kf : ℝ, 0 < Kf ∧ ∀ (X : Type) [MetricSpace X] (k : ℕ) [NeZero k] (P : WSet X),
      IsNonneg P → ∀ (B ε : ℝ), (k : ℝ) ≤ B → 0 < ε → ε < 1 / 2 →
      ∀ D : RefClustering k z P (2 ^ z) → (Fin k → X) → X → Fin k → ℝ,
      (∀ A C x i, 0 ≤ D A C x i) →
      (∀ A C x i, (1 - ε / 10) * powCost z C x i ≤ D A C x i ∧
        D A C x i ≤ (1 + ε / 10) * powCost z C x i) →
      (∀ (A : RefClustering k z P (2 ^ z)) (T : ℝ) (ω ω' : A.Ω T) C β, 1 ≤ T →
        ∑ s, (A.errVec T (ε / Mz) ω ω' (D A C) β s) ^ 2 ≤ Rz ^ 2) →
      (∀ (A : RefClustering k z P (2 ^ z)) (T : ℝ) (ω ω' : A.Ω T) (α : ℝ), 1 ≤ T → 0 < α →
        α ≤ 1 → ∃ N : Finset (A.Pairs T → ℝ), IsNet (A.gVecs T (ε / Mz) (D A) ω ω') α N ∧
          Real.log N.card ≤ B * plog ((T + k) * k / (α * (ε / Mz))) ^ c / α ^ 2) →
      ∃ Q : WSet X, IsCapCoreset k z ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ Kf * (B * ε⁻¹ ^ z) * plog (B / ε) ^ (c + 2) := by sorry

end PriceCapacities.UpperBound.Support
