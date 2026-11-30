-- Prove2me | Theorems.hex_06.hex_e0.Thm_GlobalTheory_PolarU_Conj_sinhcAd_conj
-- name    : GlobalTheory.PolarU.Conj.sinhcAd_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:16:34.622924+00:00
-- url     : https://prove2.me/theorems/06e0883a-0b3d-575c-ac0b-ad24ec23b21e
-- title:
--   Conj: sinhc Ad conj
-- statement:
--   The Conj construction uses the sinhc Ad conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PolarJacobianBlockDiagConjInvariant.lean#L91-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PolarJacobianBlockDiagConjInvariant.lean#L91-L96

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_15.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarJacobianBlockDiagConjInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolarU GlobalTheory.PolarU.Conj
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open scoped Kronecker
variable {p q : ℕ}

theorem GlobalTheory.PolarU.Conj.sinhcAd_conj {k k' : Mat p q} (h : k * k' = 1) (Y : Mat p q) :
    sinhcAd (k * Y * k') = (k ⊗ₖ k'ᵀ) * sinhcAd Y * (k' ⊗ₖ kᵀ) := by sorry
