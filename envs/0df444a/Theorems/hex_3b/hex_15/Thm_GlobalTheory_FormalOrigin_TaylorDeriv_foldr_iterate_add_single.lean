-- Prove2me | Theorems.hex_3b.hex_15.Thm_GlobalTheory_FormalOrigin_TaylorDeriv_foldr_iterate_add_single
-- name    : GlobalTheory.FormalOrigin.TaylorDeriv.foldr_iterate_add_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T17:03:50.034376+00:00
-- url     : https://prove2.me/theorems/3b15d49f-bcef-5ace-9cbd-debbfcb6bef2
-- title:
--   Taylor Deriv: foldr iterate add single
-- statement:
--   The Taylor Deriv construction uses the foldr iterate add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesDerivationEqPderiv.lean#L17-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesDerivationEqPderiv.lean#L17-L46

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesDerivationEqPderiv
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin
open GlobalTheory GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.TaylorDeriv

theorem GlobalTheory.FormalOrigin.TaylorDeriv.foldr_iterate_add_single {A ι : Type} (ds : ι → A → A) (h : ∀ a b f, ds a (ds b f) = ds b (ds a f))
    (α : ι →₀ ℕ) (a : ι) (f : A) (l : List ι) (hl : l.Nodup) (ha : a ∈ l) :
    l.foldr (fun i g => (ds i)^[(α + Finsupp.single a 1 : ι →₀ ℕ) i] g) f
      = ds a (l.foldr (fun i g => (ds i)^[α i] g) f) := by sorry
