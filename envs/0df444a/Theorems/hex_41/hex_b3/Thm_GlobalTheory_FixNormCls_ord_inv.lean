-- Prove2me | Theorems.hex_41.hex_b3.Thm_GlobalTheory_FixNormCls_ord_inv
-- name    : GlobalTheory.FixNormCls.ord_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:54:03.799927+00:00
-- url     : https://prove2.me/theorems/41b30db9-aa1e-51ef-ae09-82b91da0cda4
-- title:
--   Fix Norm Cls: ord inv
-- statement:
--   The Fix Norm Cls construction uses the ord inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeMapPrimeMap.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeMapPrimeMap.lean#L46-L48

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

theorem GlobalTheory.FixNormCls.ord_inv (P : HeightOneSpectrum (𝓞 E)) (x : E) : ord P x⁻¹ = - ord P x := by sorry
