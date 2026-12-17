-- Prove2me | Theorems.hex_27.hex_f0.Thm_P2M_GlobalTheory_Vert_Model_Hom_finite___genFibre_1cfeddc02d2a
-- name    : P2M_GlobalTheory_Vert_Model_Hom_finite___genFibre_1cfeddc02d2a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:15:34.297637+00:00
-- url     : https://prove2.me/theorems/27f0ae27-4fb5-5f83-941a-4643dcad8bdd
-- title:
--   P2 M Global Theory Vert Model Hom finite   gen Fibre 1cfeddc02d2a: P2 M Global Theory Vert Model Hom finite   gen Fibre 1cfeddc02d2a
-- statement:
--   The P2 M Global Theory Vert Model Hom finite   gen Fibre 1cfeddc02d2a construction uses the P2 M Global Theory Vert Model Hom finite   gen Fibre 1cfeddc02d2a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeDimZeroFibreDegree.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeDimZeroFibreDegree.lean#L42-L46

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_b9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeDimZeroFibreDegree
import Theorems.hex_79.hex_1f.Thm_Formalism_L2_Pj_genFibre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.Twist
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.Vert.Model.Hom
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B B' : GlobalTheory.Vert.Model O}
  (f : GlobalTheory.Vert.Model.Hom B' B)

theorem P2M_GlobalTheory_Vert_Model_Hom_finite___genFibre_1cfeddc02d2a (hr : f.relDim = 0) : Module.Finite f.fnField Γ(f.genFibre, ⊤) := by sorry

alias «GlobalTheory».«Vert».«Model».«Hom».«finite_Γ_genFibre» := P2M_GlobalTheory_Vert_Model_Hom_finite___genFibre_1cfeddc02d2a
