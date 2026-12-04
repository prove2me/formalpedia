-- Prove2me | solution 1 for GlobalTheory.T.alpha_beta_adjoint_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:23:04.041497+00:00
-- url     : https://prove2.me/submissions/f33d58dc-68b9-4184-9eb7-dff84117c739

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
theorem _root_.solution : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O), (∀ u y, u ⬝ᵥ beta B p y = pairH B (alpha B p u) y) ∧ beta B p ∘ₗ alpha B p = 0 := by
  first
  | exact GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.beta_comp_alpha
  | (intros; exact GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.beta_comp_alpha)
  | (apply GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.beta_comp_alpha <;> first | assumption | infer_instance)
