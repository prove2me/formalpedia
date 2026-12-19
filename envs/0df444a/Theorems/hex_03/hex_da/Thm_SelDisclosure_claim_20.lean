-- Prove2me | Theorems.hex_03.hex_da.Thm_SelDisclosure_claim_20
-- name    : SelDisclosure.claim_20
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:36.407059+00:00
-- url     : https://prove2.me/theorems/03dae6e2-c966-5eb5-950b-ddf9fe55c353
-- title:
--   Claim 20 — the imitation outcome is the unique inclusive announcement-proof outcome (corrected: Definition B.1 repaired)
-- statement:
--   **Claim 20.** In the main-text game $\mathcal G$ the unique inclusive announcement-proof equilibrium outcome is the imitation equilibrium outcome: an imitation equilibrium admits no credible inclusive announcement, and every perfect Bayesian equilibrium whose outcome differs from the imitation equilibrium outcome on a set of types of positive prior mass admits one.
--
--   Differences from the source:
--   - correction: Definition B.1: 'Σ_{t∈T} σ̂_M(m|t) = 1 for all m ∈ M' and 'T = {t ∈ U(M) : u_σ*(t)}' (garbled) → σ̂_M(·|t) is a distribution over the feasible messages of M for each t ∈ T; T = {t ∈ U(M) : u_σ(t) ≤ v} with positive prior mass; every message of M that is sent induces posterior mean v; reason: the condition 'u_σ*(t) ≤ v' and the positive-measure requirement are supplied by the proof of Claim 20 (PDF 39: 'T = {t ∈ U(M) : u_σ*(t) ≤ v}', 'T is a set of positive measure'); the printed normalization sums over types and is not a normalization
--   - reading: an equilibrium with a different outcome → a PBE whose outcome differs from the imitation outcome on a set of types of positive prior mass; reason: outcomes of the continuum game are compared up to prior-null sets of types: Bayes consistency only holds almost surely and every credible inclusive announcement needs a coalition of positive mass (proof of Claim 20)
--   - reading: the imitation (equivalently, truth-leaning) equilibrium outcome → the imitation equilibrium outcome; reason: the parenthetical refers to Claims 22–23, which are excluded (V2: the continuum truth-leaning notion is not pinned down)
--   - encoding: the imitation equilibrium σ* (essentially unique, Theorem 3) → every imitation equilibrium `(σ, β)` of the game (`IsImitationEq`); reason: the statement depends only on the outcome, which is the same for all imitation equilibria; quantifying over all of them adds no case
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Claim 20, p. 38 (PDF 39), with Definition B.1, p. 37 (PDF 38)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_87.hex_98.Def_SelDisclosure_HasCredibleInclusiveAnnouncement

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

/-- **Claim 20** (Gao, arXiv:2204.07191v3, Claim 20, p. 38 (PDF 39), with Definition B.1,
p. 37 (PDF 38), repaired). In the main-text game the unique inclusive announcement-proof
equilibrium outcome is the imitation equilibrium outcome: an imitation equilibrium admits no
credible inclusive announcement, and every perfect Bayesian equilibrium whose outcome differs
from the imitation equilibrium outcome (on a set of types of positive prior mass) admits one. -/
theorem claim_20 {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β) :
    ¬ HasCredibleInclusiveAnnouncement G β ∧
    ∀ (σ' : Kernel (ℝ × Fin J) (D → ℝ)) (β' : (D → ℝ) → Fin J → ℝ), IsPBE G σ' β' →
      0 < typeLaw G {t : ℝ × Fin J | t.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        outcomeAt G β' (dataset G t) ≠ outcomeAt G β (dataset G t)} →
      HasCredibleInclusiveAnnouncement G β' := by sorry

end SelDisclosure
