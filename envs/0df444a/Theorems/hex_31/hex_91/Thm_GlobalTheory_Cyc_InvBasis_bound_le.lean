-- Prove2me | Theorems.hex_31.hex_91.Thm_GlobalTheory_Cyc_InvBasis_bound_le
-- name    : GlobalTheory.Cyc.InvBasis.bound_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:35:17.726426+00:00
-- url     : https://prove2.me/theorems/319185a5-ef8b-5041-ad54-a62513209cee
-- title:
--   Inv Basis: bound le
-- statement:
--   The Inv Basis construction uses the bound le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasis.lean#L214-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasis.lean#L214-L232

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_c3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLaws
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.InvBasis

theorem GlobalTheory.Cyc.InvBasis.bound_le (l : ℕ) [hl : Fact l.Prime] (s n : ℕ) :
    (l : ℝ) ^ (n * s) * ‖(n.factorial : ℤ_[l])‖⁻¹ ≤ ((l : ℝ) ^ ((s : ℝ) + 1 / ((l : ℝ) - 1))) ^ n := by sorry
