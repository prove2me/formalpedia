-- Prove2me | Theorems.hex_3b.hex_cb.Thm_GlobalTheory_LogFirstOrder_mem_sq_of_ev
-- name    : GlobalTheory.LogFirstOrder.mem_sq_of_ev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:50:25.356058+00:00
-- url     : https://prove2.me/theorems/3bcbc8ce-2c55-521d-aed0-ca30cb0e2855
-- title:
--   Log First Order: mem sq of ev
-- statement:
--   The Log First Order construction uses the mem sq of ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTateLogNeZero.lean#L248-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTateLogNeZero.lean#L248-L264

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateLogNeZero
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
open scoped Formalism.Per
open GlobalTheory GlobalTheory.LogFirstOrder
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}
variable (K)
variable {K}

theorem GlobalTheory.LogFirstOrder.mem_sq_of_ev {L : PowerSeries ↥K.1} (h0 : PowerSeries.coeff 0 L = 0) (h1 : PowerSeries.coeff 1 L = 1)
    {x : AK K} (hx : thetaK K x = 0) (ev : Ev L x 0) : x ∈ RingHom.ker (thetaK K) ^ 2 := by sorry
