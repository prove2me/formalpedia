-- Prove2me | Theorems.hex_1f.hex_b2.Thm_GlobalTheory_CompanionTheory_Relay_gram_det_ne_zero_local_basis_cofinite
-- name    : GlobalTheory.CompanionTheory.Relay.gram_det_ne_zero_local_basis_cofinite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:50:14.967932+00:00
-- url     : https://prove2.me/theorems/1fb2c946-97fb-54f4-95c7-23c0e19bb536
-- title:
--   Relay: gram det ne zero local basis cofinite
-- statement:
--   The Relay construction uses the gram det ne zero local basis cofinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GramDetNeZeroLocalBasisCofinite.lean#L10-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GramDetNeZeroLocalBasisCofinite.lean#L10-L124

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_e4.hex_e1.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GramDetNeZeroLocalBasisCofinite
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GramDetNeZeroLocalBasisCofinite
import Theorems.hex_78.hex_42.Thm_PositivityTheory_Xgf_gram_det_ne_zero_local_basis_cofinite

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

theorem GlobalTheory.CompanionTheory.Relay.gram_det_ne_zero_local_basis_cofinite : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (I : Type) [Fintype I] [DecidableEq I] (e : I → D.La), Fintype.card I = D.p + D.q → LinearIndependent (𝓞 E) e → (gramE D e).det ≠ 0 ∧ {ℓ : Nat.Primes | ¬ IsLocBasis (𝓞 E) ℓ e}.Finite := by sorry
