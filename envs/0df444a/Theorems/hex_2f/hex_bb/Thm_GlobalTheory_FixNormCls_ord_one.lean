-- Prove2me | Theorems.hex_2f.hex_bb.Thm_GlobalTheory_FixNormCls_ord_one
-- name    : GlobalTheory.FixNormCls.ord_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:56:31.737904+00:00
-- url     : https://prove2.me/theorems/2fbbb8ce-23ec-4c9f-82f2-14cacf9fa988
-- title:
--   Fix Norm Cls: ord one
-- statement:
--   The Fix Norm Cls construction uses the ord one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeMapPrimeMap.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeMapPrimeMap.lean#L54-L55

import Mathlib
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CountSpanSingletonRingEquiv
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.FixNormCls
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.FixNormCls.ord_one (P : HeightOneSpectrum (𝓞 E)) : ord P (1 : E) = 0 := by sorry
