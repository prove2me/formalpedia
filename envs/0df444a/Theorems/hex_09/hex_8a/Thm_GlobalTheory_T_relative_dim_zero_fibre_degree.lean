-- Prove2me | Theorems.hex_09.hex_8a.Thm_GlobalTheory_T_relative_dim_zero_fibre_degree
-- name    : GlobalTheory.T.relative_dim_zero_fibre_degree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:30:06.692465+00:00
-- url     : https://prove2.me/theorems/098a95bc-25f5-5698-8043-2e11e2f0da89
-- title:
--   T: relative dim zero fibre degree
-- statement:
--   The T construction uses the relative dim zero fibre degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeDimZeroFibreDegreeStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeDimZeroFibreDegreeStatement.lean#L11-L12

import Mathlib
import Definitions.hex_b9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeDimZeroFibreDegree
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_73.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeDimZeroFibreDegreeStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.relative_dim_zero_fibre_degree : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (B B' : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B' B), f.relDim = 0 → 0 < Module.finrank f.fnField Γ(f.genFibre, ⊤) ∧ f.fibreDeg 1 = (Module.finrank f.fnField Γ(f.genFibre, ⊤) : ℚ) := by sorry
