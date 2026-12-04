-- Prove2me | Theorems.hex_29.hex_e3.Thm_P2M_GlobalTheory_Cyc_XX_mul_QQ__519ae8022289
-- name    : P2M_GlobalTheory_Cyc_XX_mul_QQ__519ae8022289
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:30:51.796407+00:00
-- url     : https://prove2.me/theorems/29e32d2d-6d08-5639-b4a3-56e7881b4be5
-- title:
--   P2 M Global Theory Cyc XX mul QQ  519ae8022289: P2 M Global Theory Cyc XX mul QQ  519ae8022289
-- statement:
--   The P2 M Global Theory Cyc XX mul QQ  519ae8022289 construction uses the P2 M Global Theory Cyc XX mul QQ  519ae8022289 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GeomSumOneAddPrime.lean#L125-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GeomSumOneAddPrime.lean#L125-L127

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_c3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLaws
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc
variable (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O]

theorem P2M_GlobalTheory_Cyc_XX_mul_QQ__519ae8022289 (s : ℕ) (hs : 1 ≤ s) :
    XX l O s * QQ l O s = (1 + PowerSeries.X) ^ l ^ s - 1 := by sorry

alias «GlobalTheory».«Cyc».«XX_mul_QQ'» := P2M_GlobalTheory_Cyc_XX_mul_QQ__519ae8022289
