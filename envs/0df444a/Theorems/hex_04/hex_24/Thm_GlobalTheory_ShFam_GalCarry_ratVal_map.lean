-- Prove2me | Theorems.hex_04.hex_24.Thm_GlobalTheory_ShFam_GalCarry_ratVal_map
-- name    : GlobalTheory.ShFam.GalCarry.ratVal_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:50:18.174601+00:00
-- url     : https://prove2.me/theorems/0424581f-f852-5ed2-abce-0cf2cfaad9ed
-- title:
--   Gal Carry: rat Val map
-- statement:
--   The Gal Carry construction uses the rat Val map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithTopOfAdelicIso.lean#L89-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithTopOfAdelicIso.lean#L89-L104

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Definitions.hex_d9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithTopOfAdelicIso
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
variable {F : Type} [Field F] [NumberField F] {Y Y' : Var F}
omit [NumberField F]

theorem GlobalTheory.ShFam.GalCarry.ratVal_map {f : Y.X ⟶ Y'.X} {ψ : Y'.Fn →+* Y.Fn} (hg : genericPt Y ≫ f = spMap ψ ≫ genericPt Y')
    (hs : f ≫ Y'.str = Y.str) {σ : F →+* ℂ} (y : Pts Y σ) (y' : Pts Y' σ) (hy : y'.1 = y.1 ≫ f)
    {a : Y'.Fn} (ha : RegAt (under y') a) : ratVal (ψ a) y = ratVal a y' := by sorry
