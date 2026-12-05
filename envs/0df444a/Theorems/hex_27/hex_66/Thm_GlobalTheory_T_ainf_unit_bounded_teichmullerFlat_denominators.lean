-- Prove2me | Theorems.hex_27.hex_66.Thm_GlobalTheory_T_ainf_unit_bounded_teichmullerFlat_denominators
-- name    : GlobalTheory.T.ainf_unit_bounded_teichmullerFlat_denominators
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:25:55.797694+00:00
-- url     : https://prove2.me/theorems/276697f6-821a-5c1e-95b8-5ac3cc2683a0
-- title:
--   T: ainf unit bounded teichmuller Flat denominators
-- statement:
--   The T construction uses the ainf unit bounded teichmuller Flat denominators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AinfUnitBoundedTeichmullerFlatDenominatorsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AinfUnitBoundedTeichmullerFlatDenominatorsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_70.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfUnitBoundedTeichmullerFlatDenominators
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_84.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfUnitBoundedTeichmullerFlatDenominatorsStatement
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

theorem GlobalTheory.T.ainf_unit_bounded_teichmullerFlat_denominators : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (a : Ainf l), IsUnit (inclW l a) → ∀ n : ℕ, ∃ (m : ℕ) (t : Ainf l), (l : Ainf l) ^ n ∣ t * a - bk.ev X ^ m := by sorry
