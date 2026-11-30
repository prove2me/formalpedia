-- Prove2me | solution 1 for GlobalTheory.T.hodge_gram_invariant_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:24:51.85664+00:00
-- url     : https://prove2.me/submissions/69b6a1e5-9702-4a6b-9d98-03f6fd1f4c3e

import Mathlib
import Definitions.hex_0b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramInvariantPullback
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_68.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramInvariantPullbackStatement
import Theorems.hex_9d.hex_7b.Thm_GlobalTheory_CompanionTheory_Relay_hodge_gram_invariant_pullback
import Theorems.hex_ac.hex_7a.Thm_PositivityTheory_Xgf_hodge_gram_invariant_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (S S' : Scheme.{0}) (t : SAB H S) (t' : SAB H S') (f : S' ⟶ S) (m : SABMap t' t f) (x' : Sp ℂ ⟶ S') (x : Sp ℂ ⟶ S) (n : ℕ) (v' : Fin n → (epsAt x' ⟶ t'.G)) (v : Fin n → (epsAt x ⟶ t.G)) (Γ : Matrix (Fin n) (Fin n) ℂ), x = x' ≫ f → (∀ k, (v k).left = (v' k).left ≫ m.φ) → (IsHodgeGram t'.G t'.PP.L x' v' Γ ↔ IsHodgeGram t.G t.PP.L x v Γ) := by
  first | exact @GlobalTheory.CompanionTheory.Relay.hodge_gram_invariant_pullback | exact GlobalTheory.CompanionTheory.Relay.hodge_gram_invariant_pullback | (intros; apply GlobalTheory.CompanionTheory.Relay.hodge_gram_invariant_pullback <;> assumption)
end _root_.GlobalTheory.T
