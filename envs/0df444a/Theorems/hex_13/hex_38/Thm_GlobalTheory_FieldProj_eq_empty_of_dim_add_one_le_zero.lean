-- Prove2me | Theorems.hex_13.hex_38.Thm_GlobalTheory_FieldProj_eq_empty_of_dim_add_one_le_zero
-- name    : GlobalTheory.FieldProj.eq_empty_of_dim_add_one_le_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:53:22.227485+00:00
-- url     : https://prove2.me/theorems/1338937a-ce61-5b02-9c7f-dc40def87a0c
-- title:
--   Field Proj: eq empty of dim add one le zero
-- statement:
--   The Field Proj construction uses the eq empty of dim add one le zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyPullbackStructureModuleIso.lean#L39-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyPullbackStructureModuleIso.lean#L39-L49

import Mathlib
import Definitions.hex_be.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLink
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_d0.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackTwistedSectionIso
import Definitions.hex_6c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportPullbackEqPreimage
import Definitions.hex_6c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetDimDropClosed
import Definitions.hex_07.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleLengthDisjointSupport
import Definitions.hex_9b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatQuasicoherentLocal
import Definitions.hex_d0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatAffineAvoiding
import Definitions.hex_a9.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMapClosedFibre
import Definitions.hex_b2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyPullbackStructureModuleIso
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Twist
open GlobalTheory GlobalTheory.FieldProj

theorem GlobalTheory.FieldProj.eq_empty_of_dim_add_one_le_zero {T : Type} [TopologicalSpace T] {S : Set T}
    (h : topologicalKrullDim S + 1 ≤ ((0 : ℕ) : WithBot ℕ∞)) : S = ∅ := by sorry
