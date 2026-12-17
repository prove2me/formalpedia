-- Prove2me | Theorems.hex_1e.hex_e0.Thm_GlobalTheory_ShFam_GalCarry_isArTop_of_adlIso
-- name    : GlobalTheory.ShFam.GalCarry.isArTop_of_adlIso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:49:11.717536+00:00
-- url     : https://prove2.me/theorems/1ee0fbfb-ad17-53b1-ab42-a86eee4b8b1e
-- title:
--   Gal Carry: is Ar Top of adl Iso
-- statement:
--   The Gal Carry construction uses the is Ar Top of adl Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithTopOfAdelicIso.lean#L207-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithTopOfAdelicIso.lean#L207-L211

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Definitions.hex_d9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithTopOfAdelicIso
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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
open GlobalTheory.TrueGeo ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.TrueGeo.InducedPull
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry

theorem GlobalTheory.ShFam.GalCarry.isArTop_of_adlIso : ∀ (F : Type) [Field F] [NumberField F] (C : GlobalTheory.TrueGeo.CxSt F) (Y Y' : Var F) (A : GlobalTheory.TrueGeo.Adl C Y) (A' : GlobalTheory.TrueGeo.Adl C Y') (φ : Y.X ≅ Y'.X) (ψ : Y'.Fn →+* Y.Fn) (u : Y.Fnˣ), AdlIso A A' φ ψ u → A.deg = A'.deg → ∀ t : ℝ, A'.IsArTop t → A.IsArTop t := by sorry
