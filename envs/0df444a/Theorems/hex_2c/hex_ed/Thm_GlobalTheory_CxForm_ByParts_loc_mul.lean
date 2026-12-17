-- Prove2me | Theorems.hex_2c.hex_ed.Thm_GlobalTheory_CxForm_ByParts_loc_mul
-- name    : GlobalTheory.CxForm.ByParts.loc_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:25:05.601322+00:00
-- url     : https://prove2.me/theorems/2ced4564-5da2-577b-84ba-348e2214bd51
-- title:
--   By Parts: loc mul
-- statement:
--   The By Parts construction uses the loc mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcIntegrationByParts.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcIntegrationByParts.lean#L72-L76

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneousStatement
import Definitions.hex_c3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDelDbarZeroStatement
import Definitions.hex_39.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLeibnizOfCommute
import Definitions.hex_f4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLinearLocal
import Definitions.hex_0d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarSumLeibniz
import Definitions.hex_f7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDelOperatorAtSumSmulLeibniz
import Definitions.hex_ed.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcIntegrationByParts
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_6a.hex_6a.Thm_GlobalTheory_CxForm_FormMul_loc_mul
import Theorems.hex_fa.hex_83.Thm_GlobalTheory_CxForm_HolAtlas_loc_mul
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory Filter
open GlobalTheory GlobalTheory.CxForm GlobalTheory.LineForm
open GlobalTheory.GoodMetric (coordVec)
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.ByParts
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)

theorem GlobalTheory.CxForm.ByParts.loc_mul (α β : A.Fld) (i : A.ι) : A.loc (α * β) i = fun v => A.loc α i v * A.loc β i v := by sorry
