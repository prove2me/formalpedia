-- Prove2me | Theorems.hex_43.hex_ff.Thm_GlobalTheory_CrysPrism_FinSupp_Bd_eq_sum
-- name    : GlobalTheory.CrysPrism.FinSupp.Bd.eq_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:55.463131+00:00
-- url     : https://prove2.me/theorems/43ffb81a-f508-50b9-81fe-37b78a4fb39b
-- title:
--   Bd: eq sum
-- statement:
--   The Bd construction uses the eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusPowMemFiniteSupportDoublePowerSeries.lean#L67-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusPowMemFiniteSupportDoublePowerSeries.lean#L67-L77

import Mathlib
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_f3.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPowMemFiniteSupportDoublePowerSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysPrism GlobalTheory.CrysPrism.FinSupp
variable {K : Type} [CommRing K]

theorem GlobalTheory.CrysPrism.FinSupp.Bd.eq_sum {M : ℕ} {F : K⟦X⟧⟦X⟧} (h : Bd M F) :
    F = ∑ i ∈ Finset.range (M + 1), C (∑ n ∈ Finset.range (M + 1),
      C (coeff n (coeff i F)) * X ^ n) * X ^ i := by sorry
