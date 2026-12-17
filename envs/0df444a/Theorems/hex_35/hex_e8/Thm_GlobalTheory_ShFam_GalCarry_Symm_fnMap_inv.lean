-- Prove2me | Theorems.hex_35.hex_e8.Thm_GlobalTheory_ShFam_GalCarry_Symm_fnMap_inv
-- name    : GlobalTheory.ShFam.GalCarry.Symm.fnMap_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:49:57.889602+00:00
-- url     : https://prove2.me/theorems/35e8164b-196e-5d68-aa20-a7e2cc909d51
-- title:
--   Symm: fn Map inv
-- statement:
--   The Symm construction uses the fn Map inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicIsoSymm.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicIsoSymm.lean#L27-L35

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_1d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicIsoSymm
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
open GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Symm
variable {F : Type} [Field F] {Y Y' : Var F}

theorem GlobalTheory.ShFam.GalCarry.Symm.fnMap_inv {f : Y.X ⟶ Y'.X} {g : Y'.X ⟶ Y.X} (hfg : f ≫ g = 𝟙 _) {ψ : Y'.Fn →+* Y.Fn} {ψ' : Y.Fn →+* Y'.Fn}
    (h : genericPt Y ≫ f = spMap ψ ≫ genericPt Y') (h' : genericPt Y' ≫ g = spMap ψ' ≫ genericPt Y) (a : Y.Fn) :
    ψ (ψ' a) = a := by sorry
