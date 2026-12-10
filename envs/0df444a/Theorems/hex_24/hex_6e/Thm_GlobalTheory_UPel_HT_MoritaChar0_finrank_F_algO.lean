-- Prove2me | Theorems.hex_24.hex_6e.Thm_GlobalTheory_UPel_HT_MoritaChar0_finrank_F_algO
-- name    : GlobalTheory.UPel.HT.MoritaChar0.finrank_F_algO
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T09:17:48.85634+00:00
-- url     : https://prove2.me/theorems/246ef6bd-afd1-558c-bf60-8cbee78cd4a6
-- title:
--   Morita Char0: finrank F alg O
-- statement:
--   The Morita Char0 construction uses the finrank F alg O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorTensorOrderAlgEquivMatrixCharZero.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorTensorOrderAlgEquivMatrixCharZero.lean#L49-L52

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_e7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfIsSemisimpleRing
import Definitions.hex_cf.hex_f2.Def_GroundTheory_Brauer_BaseChangeCSA
import Definitions.hex_23.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTensorOrderAlgEquivMatrixCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.MoritaChar0
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
attribute [local instance] algebraFAlgO

theorem GlobalTheory.UPel.HT.MoritaChar0.finrank_F_algO : Module.finrank D.F D.algO = D.m ^ 2 := by sorry
