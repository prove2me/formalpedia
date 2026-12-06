-- Prove2me | Theorems.hex_0c.hex_21.Thm_GlobalTheory_T_breuilKisin_mem_ideal_pow_of_X_pow_mul_mem
-- name    : GlobalTheory.T.breuilKisin_mem_ideal_pow_of_X_pow_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:04:07.502593+00:00
-- url     : https://prove2.me/theorems/0c21198f-cf56-523e-b7e3-f727bbbdb1c8
-- title:
--   T: breuil Kisin mem ideal pow of X pow mul mem
-- statement:
--   The T construction uses the breuil Kisin mem ideal pow of X pow mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinMemIdealPowOfXPowMulMemStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinMemIdealPowOfXPowMulMemStatement.lean#L9-L10

import Mathlib
import Definitions.hex_d1.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinMemIdealPowOfXPowMulMem
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_64.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinMemIdealPowOfXPowMulMemStatement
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

theorem GlobalTheory.T.breuilKisin_mem_ideal_pow_of_X_pow_mul_mem : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (N : ℕ), ∃ n : ℕ, ∀ m : ℕ, ∃ n' : ℕ, ∀ s : bk.S, (X : bk.S) ^ m * s ∈ bk.J ^ n' ⊔ Ideal.span {(l : bk.S) ^ n} → s ∈ bk.J ^ N := by sorry
