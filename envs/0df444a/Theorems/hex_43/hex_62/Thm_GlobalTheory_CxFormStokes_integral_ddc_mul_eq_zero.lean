-- Prove2me | Theorems.hex_43.hex_62.Thm_GlobalTheory_CxFormStokes_integral_ddc_mul_eq_zero
-- name    : GlobalTheory.CxFormStokes.integral_ddc_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:38:17.646449+00:00
-- url     : https://prove2.me/theorems/43620d2a-463e-5bf9-8750-fbbfb76b9f81
-- title:
--   Cx Form Stokes: integral ddc mul eq zero
-- statement:
--   The Cx Form Stokes construction uses the integral ddc mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDdcClosedFormZero.lean#L19-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDdcClosedFormZero.lean#L19-L38

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_54.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDelStatement
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormDbarStatement
import Definitions.hex_ce.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormMulStatement
import Definitions.hex_53.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelMulOfDelEqZeroStatement
import Definitions.hex_36.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormSmulDelSmulStatement
import Definitions.hex_e3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSmoothPartitionUnityHolAtlasStatement
import Definitions.hex_8a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIntegralFinSumCompactStatement
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDelChartSupportedMulFormEqZeroStatement
import Definitions.hex_ef.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasDelFinsetSumStatement
import Definitions.hex_9d.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDdcClosedFormZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CxFormStokes

theorem GlobalTheory.CxFormStokes.integral_ddc_mul_eq_zero : ∀ {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) (η Z : A.Fld), A.IsForm η → A.IsForm Z → A.del Z = 0 →
    A.dbar Z = 0 → A.integral (A.ddc η * Z) = 0 := by sorry
