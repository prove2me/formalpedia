-- Prove2me | Theorems.hex_24.hex_62.Thm_GlobalTheory_CrossOrbit_crossTerm_empty
-- name    : GlobalTheory.CrossOrbit.crossTerm_empty
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:04:58.92277+00:00
-- url     : https://prove2.me/theorems/2462d646-8079-4360-ad08-c341cd3624d3
-- title:
--   Cross Orbit: cross Term empty
-- statement:
--   The Cross Orbit construction uses the cross Term empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L43-L47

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
variable {G Γ : Type} [Group G] [Group Γ] [Fintype Γ]

theorem GlobalTheory.CrossOrbit.crossTerm_empty (φ : Γ →* MulAut G) (a b : G → ℂ) (g : G) :
    crossTerm φ a b ∅ g = ∏ t : Γ, b (φ t g) := by sorry
