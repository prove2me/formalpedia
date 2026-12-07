-- Prove2me | Theorems.hex_3d.hex_91.Thm_GlobalTheory_ValConj_isLocallyConstant_apply
-- name    : GlobalTheory.ValConj.isLocallyConstant_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:21:36.888897+00:00
-- url     : https://prove2.me/theorems/3d9139c4-6003-58e9-bd22-c495e77e7673
-- title:
--   Val Conj: is Locally Constant apply
-- statement:
--   The Val Conj construction uses the is Locally Constant apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisSmulEqValuationSubringOverDvr.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisSmulEqValuationSubringOverDvr.lean#L10-L17

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_d0.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTransitiveOnValuationRingsStatement
import Definitions.hex_fe.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisSmulEqValuationSubringOverDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open GlobalTheory.Published GlobalTheory.Published.AbVarRed
open GlobalTheory GlobalTheory.ValConj

theorem GlobalTheory.ValConj.isLocallyConstant_apply {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] (x : Ω) :
    IsLocallyConstant (fun g : Ω ≃ₐ[K] Ω => g x) := by sorry
