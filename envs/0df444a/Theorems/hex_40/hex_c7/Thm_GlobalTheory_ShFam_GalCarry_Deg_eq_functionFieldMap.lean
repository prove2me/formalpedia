-- Prove2me | Theorems.hex_40.hex_c7.Thm_GlobalTheory_ShFam_GalCarry_Deg_eq_functionFieldMap
-- name    : GlobalTheory.ShFam.GalCarry.Deg.eq_functionFieldMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:48:04.589668+00:00
-- url     : https://prove2.me/theorems/40c7bf17-836a-5710-a977-33f744ff04b3
-- title:
--   Deg: eq function Field Map
-- statement:
--   The Deg construction uses the eq function Field Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionOfDivisorIso.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionOfDivisorIso.lean#L17-L22

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_bf.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartierDivisorDominantPullbackWithClass
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionOfDivisorIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Deg
open GlobalTheory.CechPic GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
variable {F : Type} [Field F] {Y Y' : Var F}

theorem GlobalTheory.ShFam.GalCarry.Deg.eq_functionFieldMap {f : Y.X ⟶ Y'.X} [IsDominant f] {ψ : Y'.Fn →+* Y.Fn}
    (h : genericPt Y ≫ f = spMap ψ ≫ genericPt Y') (a : Y'.Fn) : ψ a = GlobalTheory.functionFieldMap f a := by sorry
