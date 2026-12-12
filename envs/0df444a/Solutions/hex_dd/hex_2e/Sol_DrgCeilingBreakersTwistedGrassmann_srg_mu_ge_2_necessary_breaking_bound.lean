-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.srg_mu_ge_2_necessary_breaking_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:31:02.649705+00:00
-- url     : https://prove2.me/submissions/8fd92605-5636-4184-aa84-5a715cd2d954

import Mathlib.Tactic
import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem solution (v k lam mu : Int)
    (hv : v ≥ 5) (hk : k ≥ 3) (hmu : mu ≥ 2) (hlam_nonneg : lam ≥ 0) :
    -- If lam <= 2, then parabola margin numerator is strictly positive for ALL mu >= 2!
    (lam ≤ 2 → parabolaMarginNum v k lam mu > 0) ∧
    -- Specifically at mu = 2, breaking requires lam^2 >= 9 (i.e. lam >= 3)!
    (parabolaMarginNum v k lam 2 < 0 → lam ≥ 3) := by
  have key : ∀ m : Int, m ≥ 2 → lam ≤ 2 → parabolaMarginNum v k lam m > 0 := by
    intro m hm hl
    unfold parabolaMarginNum
    have h1 : lam * lam ≤ 4 := by nlinarith
    have h2 : 0 ≤ k * (m - 2) := mul_nonneg (by omega) (by omega)
    have h3 : 0 ≤ v * (2 * (k * (m - 2)) + 4 * m - lam * lam - (4*m - 4)) := by
      apply mul_nonneg (by omega); nlinarith
    nlinarith
  refine ⟨key mu hmu, fun h => ?_⟩
  by_contra hc
  have := key 2 le_rfl (by omega)
  omega
