-- Prove2me | Theorems.hex_37.hex_d0.Thm_GlobalTheory_T_finite_type_over_integers_model
-- name    : GlobalTheory.T.finite_type_over_integers_model
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:11:43.372411+00:00
-- url     : https://prove2.me/theorems/37d0f909-4495-5c3a-b51c-42ee60f3a435
-- title:
--   T: finite type over integers model
-- statement:
--   The T construction uses the finite type over integers model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteTypeOverIntegersModelStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteTypeOverIntegersModelStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f4.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteTypeOverIntegersModel
import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_65.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteTypeOverIntegersModelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_type_over_integers_model : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (κ : Type) [Finite κ] (x : κ → Ω), (∀ q : X, genPt ξ ⤳ q) → CoordTie ℤ ξ x → ∃ s : X ⟶ Spec (CommRingCat.of ℤ), LocallyOfFiniteType s ∧ QuasiCompact s ∧ ξ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap ℤ Ω)) := by sorry
