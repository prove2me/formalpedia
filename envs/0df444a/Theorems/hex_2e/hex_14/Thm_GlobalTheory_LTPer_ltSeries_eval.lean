-- Prove2me | Theorems.hex_2e.hex_14.Thm_GlobalTheory_LTPer_ltSeries_eval
-- name    : GlobalTheory.LTPer.ltSeries_eval
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:24:32.306867+00:00
-- url     : https://prove2.me/theorems/2e14511d-c95a-5bd0-b69e-dd6f7ff6a71c
-- title:
--   LTPer: lt Series eval
-- statement:
--   The LTPer construction uses the lt Series eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LtSeriesCoeffEqZero.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LtSeriesCoeffEqZero.lean#L33-L38

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_fc.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateEndomorphismUniqueStatement
import Definitions.hex_19.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodGaloisExpansionStatement
import Definitions.hex_8c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodThetaKernelStatement
import Definitions.hex_f8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateLogNeZeroStatement
import Definitions.hex_ca.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LtSeriesCoeffEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory GlobalTheory.LTPer
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LTPer.ltSeries_eval (K : FinExt l) (π : ↥(OL K)) (ω : AK K) :
    inO K π * ω + ω ^ resCard K =
      ∑ j ∈ Finset.range (resCard K + 2), inO K (PowerSeries.coeff j (ltSeries K π)) * ω ^ j := by sorry
