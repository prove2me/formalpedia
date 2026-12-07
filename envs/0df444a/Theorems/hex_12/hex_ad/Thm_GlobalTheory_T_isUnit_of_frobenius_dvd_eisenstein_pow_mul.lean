-- Prove2me | Theorems.hex_12.hex_ad.Thm_GlobalTheory_T_isUnit_of_frobenius_dvd_eisenstein_pow_mul
-- name    : GlobalTheory.T.isUnit_of_frobenius_dvd_eisenstein_pow_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:31:50.837663+00:00
-- url     : https://prove2.me/theorems/12adcca6-35f3-5128-96d1-ea07929da34b
-- title:
--   T: is Unit of frobenius dvd eisenstein pow mul
-- statement:
--   The T construction uses the is Unit of frobenius dvd eisenstein pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitOfFrobeniusDvdEisensteinPowMulStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitOfFrobeniusDvdEisensteinPowMulStatement.lean#L9-L10

import Mathlib
import Definitions.hex_8d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitOfFrobeniusDvdEisensteinPowMul
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_cc.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitOfFrobeniusDvdEisensteinPowMulStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isUnit_of_frobenius_dvd_eisenstein_pow_mul : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K), ∀ g : bk.S, ¬ (l : bk.S) ∣ g → ∀ M : ℕ, frobS l bk.a g ∣ bk.E ^ M * g → IsUnit g := by sorry
