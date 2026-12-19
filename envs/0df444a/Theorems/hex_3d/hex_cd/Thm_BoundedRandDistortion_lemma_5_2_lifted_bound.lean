-- Prove2me | Theorems.hex_3d.hex_cd.Thm_BoundedRandDistortion_lemma_5_2_lifted_bound
-- name    : BoundedRandDistortion.lemma_5_2_lifted_bound
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:20.486137+00:00
-- url     : https://prove2.me/theorems/3dcd1e0d-8278-50ef-8741-fe86d552a8a7
-- title:
--   Lemma 5.2 — pointwise lifted bound $\ell(D,t)\le\min\{\frac12,r(t)\}+2\varepsilon$ below $\tau$
-- statement:
--   Let $0\le\varepsilon<1/\sqrt{10}$ and let $D$ be an $\varepsilon^2$-RepApx Maximal Lottery. For every biased metric and every $0\le t<\tau$: $\ell(D,t)\le\min\{\frac12,r(t)\}+2\varepsilon$.
--
--   Differences from the source:
--   - reading: ε < 1/√10 → 0 ≤ ε < 1/√10; reason: ε is an approximation parameter; ε²-RepApx and τ are meant for ε ≥ 0
--   - reading: s_{i≻D}, s_{D≻D′} literally average the indicator 1[i ≻_v j], which is 0 for i = j → lottery fractions average s_{i≻j} with the stipulated s_{j≻j} = 1/2 (sCandLot, sLotCand, sLot); reason: the paper stipulates s_{j≻j} = 1/2 (PDF 7) and uses it inside lottery fractions (s_{D≻D} = 1/2, PDF 28; proof of Fact 4.3, PDF 21; value 1/2 of the constant-sum Condorcet game)
-- source:
--   arXiv:2602.08871v2, Lemma 5.2, p. 24 (PDF 26)

import Definitions.hex_0b.hex_67.Def_BoundedRandDistortion_IsRepApxMaximalLottery
import Definitions.hex_dc.hex_e6.Def_BoundedRandDistortion_tau

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Lemma 5.2 (PDF p. 26). Let `0 ≤ ε < 1/√10` and `D` an `ε²`-RepApx Maximal Lottery. For any
biased metric and any `0 ≤ t < τ`: `ℓ(D, t) ≤ min{1/2, r(t)} + 2ε`. -/
theorem lemma_5_2_lifted_bound {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1 / Real.sqrt 10) (D : C → ℝ) (hD : IsRepApxMaximalLottery E (ε ^ 2) D)
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t < tau B D ε) :
    ell E B D t ≤ min (1 / 2) (rFun E B t) + 2 * ε := by sorry

end BoundedRandDistortion
