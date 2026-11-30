-- Prove2me | Theorems.hex_2e.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_TwistInterior_lift_transfer
-- name    : GlobalTheory.CompanionTheory.Ar.TwistInterior.lift_transfer
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:01:48.607958+00:00
-- url     : https://prove2.me/theorems/2e7257e4-9a8a-5931-a9a2-a078a0a0b34a
-- title:
--   Twist Interior: lift transfer
-- statement:
--   The Twist Interior construction uses the lift transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeComponentTwistFrameCompat.lean#L22-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeComponentTwistFrameCompat.lean#L22-L49

import Mathlib
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_24.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorIffStatement
import Definitions.hex_7d.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EqOfEqGenericProjectiveStatement
import Definitions.hex_e5.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentTwistFrameCompat
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TwistInterior

theorem GlobalTheory.CompanionTheory.Ar.TwistInterior.lift_transfer {X X' W W' V : Scheme.{0}} {Ω : Type} [Field Ω] {R : Type} [CommRing R]
    (e : X' ≅ X) (ξ : Sp Ω ⟶ X) (ξ' : Sp Ω ⟶ X') (hξ : ξ' ≫ e.hom = ξ)
    (hgen : IsCptGen ξ') (hall : ∀ q : X', genPt ξ' ⤳ q) (hdom : ∀ p : X', IsDomain (X'.presheaf.stalk p))
    (sW : W ⟶ Sp R) (hproj : IsProjOver sW)
    (f : X ⟶ W) (f' : X' ⟶ W') (j : V ⟶ W) (j' : V ⟶ W') [Mono j'] (Ψ : V ≅ V) (x x' : Sp Ω ⟶ V)
    (hx : x' ≫ Ψ.inv = x) (hf : ξ ≫ f = x ≫ j) (hf' : ξ' ≫ f' = x' ≫ j') (p : X')
    (hu : ∃ u' : Spec (X'.presheaf.stalk p) ⟶ V, u' ≫ j' = X'.fromSpecStalk p ≫ f') :
    ∃ u : Spec (X.presheaf.stalk (e.hom p)) ⟶ V, u ≫ j = X.fromSpecStalk (e.hom p) ≫ f := by sorry
