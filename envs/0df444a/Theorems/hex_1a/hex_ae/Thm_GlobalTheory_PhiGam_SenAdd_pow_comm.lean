-- Prove2me | Theorems.hex_1a.hex_ae.Thm_GlobalTheory_PhiGam_SenAdd_pow_comm
-- name    : GlobalTheory.PhiGam.SenAdd.pow_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:09:57.38989+00:00
-- url     : https://prove2.me/theorems/1aae34a6-3147-5860-964f-06c829199e84
-- title:
--   Sen Add: pow comm
-- statement:
--   The Sen Add construction uses the pow comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GmultTransport.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GmultTransport.lean#L33-L41

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_a7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityQuotientAdditiveChain
import Definitions.hex_67.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GmultTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.SenAdd
variable {k A B : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

theorem GlobalTheory.PhiGam.SenAdd.pow_comm (T : Module.End k A) (T' : Module.End k B) (h : A →ₗ[k] B) (hT : ∀ y, h (T y) = T' (h y))
    (x : k) (m : ℕ) (y : A) :
    h (((T - algebraMap k (Module.End k A) x) ^ m) y) = ((T' - algebraMap k (Module.End k B) x) ^ m) (h y) := by sorry
