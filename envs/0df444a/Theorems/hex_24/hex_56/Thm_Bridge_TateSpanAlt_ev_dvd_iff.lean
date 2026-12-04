-- Prove2me | Theorems.hex_24.hex_56.Thm_Bridge_TateSpanAlt_ev_dvd_iff
-- name    : Bridge.TateSpanAlt.ev_dvd_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:53:34.043055+00:00
-- url     : https://prove2.me/theorems/24561659-f096-5a44-944a-b4df0bfabd26
-- title:
--   Tate Span Alt: ev dvd iff
-- statement:
--   The Tate Span Alt construction uses the ev dvd iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowerSeriesEvaluation.lean#L43-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowerSeriesEvaluation.lean#L43-L62

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvFilD
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.MemLoc
open scoped Formalism.Per
open Bridge Bridge.TateSpanAlt

theorem Bridge.TateSpanAlt.ev_dvd_iff {L A : Type*} [Field L] [CommRing A] [IsDomain A] (t : A) (ht0 : t ≠ 0)
    (htu : ¬ IsUnit t) (ι : L →+* A)
    (ev : PowerSeries L →+* A) (hC : ∀ c, ev (PowerSeries.C c) = ι c) (hX : ev PowerSeries.X = t)
    (f : PowerSeries L) (M : ℕ) :
    t ^ M ∣ ev f ↔ (PowerSeries.X : PowerSeries L) ^ M ∣ f := by sorry
