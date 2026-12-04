-- Prove2me | solution 2 for GlobalTheory.T.alpha_beta_adjoint_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:39:16.263482+00:00
-- url     : https://prove2.me/submissions/d8fd5040-41a0-4c8b-95ec-2ef8db9dd6ce

import Mathlib
import Definitions.hex_ff.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaAdjointExact
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_84.hex_88.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaAdjointExactStatement
import Theorems.hex_4a.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_beta_comp_alpha


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O), (∀ u y, u ⬝ᵥ beta B p y = pairH B (alpha B p u) y) ∧ beta B p ∘ₗ alpha B p = 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.beta_comp_alpha | exact GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.beta_comp_alpha | (intros; apply GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.beta_comp_alpha <;> assumption)
end _root_.GlobalTheory.T
