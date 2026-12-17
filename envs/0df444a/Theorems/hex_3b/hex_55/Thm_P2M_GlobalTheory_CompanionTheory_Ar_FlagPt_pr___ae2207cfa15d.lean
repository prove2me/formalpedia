-- Prove2me | Theorems.hex_3b.hex_55.Thm_P2M_GlobalTheory_CompanionTheory_Ar_FlagPt_pr___ae2207cfa15d
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_FlagPt_pr___ae2207cfa15d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:43:49.309514+00:00
-- url     : https://prove2.me/theorems/3b55e1d8-d798-5717-8a98-b5ab70c00cb9
-- title:
--   P2 M Global Theory Companion Theory Ar Flag Pt pr   ae2207cfa15d: P2 M Global Theory Companion Theory Ar Flag Pt pr   ae2207cfa15d
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flag Pt pr   ae2207cfa15d construction uses the P2 M Global Theory Companion Theory Ar Flag Pt pr   ae2207cfa15d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/OverPrOfFnAlgClosed.lean#L100-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/OverPrOfFnAlgClosed.lean#L100-L101

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagTorusAlgebraicallyClosed
import Definitions.hex_33.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexPointsNonemptyDenseVariety
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_ca.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotIsBettiZero
import Definitions.hex_a2.hex_60.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotRedDouble
import Definitions.hex_31.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverPrOfFnAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : Model Xo c β} {F : Type} [Field F] {e : F ≃+* c.F} {σ : c.F →+* ℂ}
variable {N : ℕ} {U : Formalism.L2.PjFree.Unf Xo c σ N} (Φ : FlagTor Z e U)
variable {Φ} {k : U.Comp} {x : (U.X k).dom}

theorem P2M_GlobalTheory_CompanionTheory_Ar_FlagPt_pr___ae2207cfa15d (hc : CarriedC (Φ.C k) (U.un k x)) :
    (pr Φ k x.1).1 ≫ (Φ.C k).π = GlobalTheory.AllWt.ptF (S := CAt σ) (U.un k x) ≫ Z.jQ := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«FlagPt».«pr_π» := P2M_GlobalTheory_CompanionTheory_Ar_FlagPt_pr___ae2207cfa15d
