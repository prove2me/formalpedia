-- Prove2me | Theorems.hex_10.hex_89.Thm_GlobalTheory_ShFam_GalCarry_Tw_isDominant_spMap_genericPt
-- name    : GlobalTheory.ShFam.GalCarry.Tw.isDominant_spMap_genericPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:50:16.081353+00:00
-- url     : https://prove2.me/theorems/10891ec6-387c-5812-87ba-0cf4b925d998
-- title:
--   Tw: is Dominant sp Map generic Pt
-- statement:
--   The Tw construction uses the is Dominant sp Map generic Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedIsoGenericRelation.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedIsoGenericRelation.lean#L15-L26

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_91.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriedFrameTriangularThroughStalkFrames
import Definitions.hex_ee.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldMapCompConstFn
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedIsoGenericRelation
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
  GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Tw

theorem GlobalTheory.ShFam.GalCarry.Tw.isDominant_spMap_genericPt {F : Type} [Field F] (Y : Var F) {K : Type} [Field K] (a : Y.Fn →+* K) :
    IsDominant (spMap a ≫ genericPt Y) := by sorry
