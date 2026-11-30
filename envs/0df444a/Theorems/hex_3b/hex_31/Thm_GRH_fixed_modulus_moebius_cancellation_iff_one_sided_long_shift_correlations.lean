-- Prove2me | Theorems.hex_3b.hex_31.Thm_GRH_fixed_modulus_moebius_cancellation_iff_one_sided_long_shift_correlations
-- name    : GRH.fixed_modulus_moebius_cancellation_iff_one_sided_long_shift_correlations
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T16:19:32.446388+00:00
-- url     : https://prove2.me/theorems/3b315b90-36b8-5c39-8986-bed21bc3b21b
-- title:
--   One signed long-shift correlation criterion at each modulus and scale
-- statement:
--   At each fixed positive modulus, the centered progression power bounds for all reduced classes are equivalent to a single upper bound on an explicit signed rational correlation at every dyadic scale and exponent. Set H=floor(D^(2σ−1)) and retain only congruent reduced pairs with |m−n|>qH. At exponent σ the bound F≤CD^(2σ) directly implies every old low-order finite-binomial test at that same exponent. The same exponent is obtained using the fixed band H=2^floor(sqrt(j)), shared by every exponent. At q=1 those fixed-band upper bounds characterize ordinary RH. The all-moduli theorem is equivalent to having arbitrarily large k for which this one fixed-band correlation sequence has exponent 2θ at q=(k+2)!, with θ=1/2+1/(k+3). Only scales satisfying q<D^(2−2θ) z^(qH) need an arithmetic estimate; the complementary range is already proved with constant 32.
-- source:
--   Developed for the Masullo RH specialization and the centered Möbius progression theorem on Prove2Me. Uses the proved fixed-modulus finite-binomial equivalence.

import Definitions.hex_74.hex_43.Def_GRH_FactorialMoebius
import Definitions.hex_ac.hex_c9.Def_GRH_MoebiusCorrelation
open Finset GRH.BinomialMoebius GRH.MoebiusCorrelation GRH.FactorialMoebius

theorem GRH.fixed_modulus_moebius_cancellation_iff_one_sided_long_shift_correlations :
    (∀ (q : ℕ) [NeZero q],
      (centered q ↔ ∀ σ : ℝ, 1/2<σ → σ<1 → correlationBound q σ) ∧
      (∀ σ : ℝ, 1/2<σ → (correlationBound q σ ↔ fixedBound q σ) ∧
        (correlationBound q σ → ∀ a : ZMod q, IsUnit a → classTests a σ) ∧ (restrictedBound q σ ↔ fixedBound q σ))) ∧
    (RiemannHypothesis ↔ ∀ σ : ℝ, 1/2<σ → σ<1 → fixedBound 1 σ) ∧
    (GRH.OneSidedMoebius.centeredBound ↔ cofinalCorrelation) := by sorry
