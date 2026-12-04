-- Prove2me | Theorems.hex_02.hex_6d.Thm_P2M_GlobalTheory_BSP_OEmod___apply_492e60b46acb
-- name    : P2M_GlobalTheory_BSP_OEmod___apply_492e60b46acb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:27:03.674271+00:00
-- url     : https://prove2.me/theorems/026dfbba-3f58-5625-aca0-410a8ed027d0
-- title:
--   P2 M Global Theory BSP OEmod   apply 492e60b46acb: P2 M Global Theory BSP OEmod   apply 492e60b46acb
-- statement:
--   The P2 M Global Theory BSP OEmod   apply 492e60b46acb construction uses the P2 M Global Theory BSP OEmod   apply 492e60b46acb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinOEModPrimeLaurentField.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinOEModPrimeLaurentField.lean#L17-L18

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_82.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfDivisibilityBreuilKisinFactsStatement
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinOEModPrimeLaurentField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.OEmod
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} (bk : BK K)

theorem P2M_GlobalTheory_BSP_OEmod___apply_492e60b46acb (s : bk.S) : ψ bk s = algebraMap (OCb l) (Cb l) ((bk.ev s).coeff 0) := by sorry

alias «GlobalTheory».«BSP».«OEmod».«ψ_apply» := P2M_GlobalTheory_BSP_OEmod___apply_492e60b46acb
