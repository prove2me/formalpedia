-- Prove2me | Theorems.hex_42.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptIn_exists_isTie
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.CptIn.exists_isTie
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:28:04.06253+00:00
-- url     : https://prove2.me/theorems/42c8831d-b148-50cc-a763-c564cd5d39c7
-- title:
--   Cpt In: exists is Tie
-- statement:
--   The Cpt In construction uses the exists is Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeComponentMatchesModelComponent.lean#L13-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeComponentMatchesModelComponent.lean#L13-L116

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_a7.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompCompareFlag
import Definitions.hex_ec.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericPointFieldIso
import Definitions.hex_eb.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentMatchesModelComponent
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CptIn

theorem GlobalTheory.CompanionTheory.Ar.Flat.CptIn.exists_isTie : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) [NumberField c.F] (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (U : Set (Xo.XF c)) (Z : CptOver Y U) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y), genPt 𝔐.ξ₀ = genPt (Z.ξ₀ ≫ Y.j) → ∃ (i : Z.Ω →+* Ω) (j : Z.V →+ 𝔐.Li), CptIn.IsTie Z 𝔐 i j := by sorry
