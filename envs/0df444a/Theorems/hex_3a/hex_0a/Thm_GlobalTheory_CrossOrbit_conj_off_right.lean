-- Prove2me | Theorems.hex_3a.hex_0a.Thm_GlobalTheory_CrossOrbit_conj_off_right
-- name    : GlobalTheory.CrossOrbit.conj_off_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:05:13.920844+00:00
-- url     : https://prove2.me/theorems/3a0a9f42-182a-43e2-bb23-80c5eadb08b5
-- title:
--   Cross Orbit: conj off right
-- statement:
--   The Cross Orbit construction uses the conj off right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L129-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L129-L131

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
import Definitions.hex_4b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterSemidirectOrbitCrossTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CrossOrbit
variable {G Γ : Type} [Group G] [Group Γ]

theorem GlobalTheory.CrossOrbit.conj_off_right (φ : Γ →* MulAut G) (x : G ⋊[φ] Γ) (δ : G) (s : Γ) :
    (x⁻¹ * (inl δ * inr s) * x).right = x.right⁻¹ * s * x.right := by sorry
