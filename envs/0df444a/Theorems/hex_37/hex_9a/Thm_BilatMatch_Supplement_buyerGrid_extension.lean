-- Prove2me | Theorems.hex_37.hex_9a.Thm_BilatMatch_Supplement_buyerGrid_extension
-- name    : BilatMatch.Supplement.buyerGrid_extension
-- status  : Proved
-- author  : @plainreed
-- created : 2026-11-29T13:33:55.776132+00:00
-- url     : https://prove2.me/theorems/379a2812-a728-526d-9591-3bf53abed0c3
-- title:
--   Lifting a buyer-grid mechanism to the original report domains
-- statement:
--   Fix a finite matching market with bounded independent priors. Round only the buyers down on finite grids that reach below their types almost surely. Keep every seller law fixed. Every admissible, incentive-compatible and individually rational mechanism on the rounded market's natural domains that trades only at positive surplus and has bounded normalized own-report envelope payments admits a whole-line extension on the original market with the same expected revenue and weakly higher expected gains from trade.
-- source:
--   Supporting lemma for the application of report extension in the proof of Theorem 3.9, Liu, Qin and Wang, held STOC submission 1538, pp. 16 and 33. This formulation allows agent-specific natural domains and almost-sure coverage by the buyer grids. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1538.pdf

import Mathlib
import Definitions.hex_1d.hex_5c.Def_BilatMatch_priorClasses
import Definitions.hex_76.hex_10.Def_BilatMatch_rounding

open MeasureTheory

namespace BilatMatch.Supplement

open BilatMatch

/-- Finite-market buyer rounding with individual natural report domains.
The buyer grid only has to cover types from below almost surely. The laws of
all sellers are held fixed. A bounded normalized mechanism on the natural
report domains of the rounded market lifts to a whole-line admissible mechanism
on the original market, preserving revenue and weakly increasing gains. -/
theorem buyerGrid_extension {B S : Type*} [Fintype B] [Fintype S] (I : Market B S)
    (hI : I.IsValid) (hbound : ∀ u, ∃ K : ℝ, I.law u (Set.Icc (-K) K)ᶜ = 0)
    (G : B → Finset ℝ) (hcover : ∀ i, ∀ᵐ t ∂I.buyerLaw i, ∃ g ∈ G i, g ≤ t)
    (D : B ⊕ S → Set ℝ) :
    let J := I.withLaws (Sum.elim (fun i => (I.buyerLaw i).map (floorTo (G i : Set ℝ))) I.sellerLaw)
    ∀ (hD : ∀ u, IsNaturalDomain (J.law u) (D u))
    (A : Mechanism J) (hadm : A.Admissible) (hbic : A.IsBICOn D) (hiir : A.IsIIROn D)
    (henv : A.IsNormalizedEnvelope D) (hpos : A.PosSurplusOn (domainProfiles D))
    (hpay : ∃ K : ℝ, ∀ θ ∈ domainProfiles D, ∀ u, |A.pay θ u| ≤ K),
    ∃ A' : Mechanism I, A'.Admissible ∧ A'.IsBICOn (wholeLine B S) ∧
      A'.IsIIROn (wholeLine B S) ∧ A.GFT ≤ A'.GFT ∧ A'.Rev = A.Rev := by sorry

end BilatMatch.Supplement
