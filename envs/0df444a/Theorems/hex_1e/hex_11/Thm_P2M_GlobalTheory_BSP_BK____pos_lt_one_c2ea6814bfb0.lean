-- Prove2me | Theorems.hex_1e.hex_11.Thm_P2M_GlobalTheory_BSP_BK____pos_lt_one_c2ea6814bfb0
-- name    : P2M_GlobalTheory_BSP_BK____pos_lt_one_c2ea6814bfb0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:27:42.73773+00:00
-- url     : https://prove2.me/theorems/1e116757-2934-5a25-99a4-a560a030ca6c
-- title:
--   P2 M Global Theory BSP BK    pos lt one c2ea6814bfb0: P2 M Global Theory BSP BK    pos lt one c2ea6814bfb0
-- statement:
--   The P2 M Global Theory BSP BK    pos lt one c2ea6814bfb0 construction uses the P2 M Global Theory BSP BK    pos lt one c2ea6814bfb0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineDiscPeriodsFrobeniusEqMul.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineDiscPeriodsFrobeniusEqMul.lean#L40-L45

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_91.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinAinfDiscIsDomainNormBoundsStatement
import Definitions.hex_cd.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscToDiscInjectiveOfAdicBasisStatement
import Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisinStatement
import Definitions.hex_92.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineDiscPeriodsFrobeniusEqMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.BSP
variable {l : ℕ} [hl : Fact l.Prime]

theorem P2M_GlobalTheory_BSP_BK____pos_lt_one_c2ea6814bfb0 {K : FinExt l} (bk : BK K) : 0 < bk.ρ₀ ∧ bk.ρ₀ < 1 := by sorry

alias «GlobalTheory».«BSP».«BK».«ρ₀_pos_lt_one» := P2M_GlobalTheory_BSP_BK____pos_lt_one_c2ea6814bfb0
