-- Prove2me | Theorems.hex_39.hex_0e.Thm_GlobalTheory_KA_continuous_untwist
-- name    : GlobalTheory.KA.continuous_untwist
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T13:46:15.57602+00:00
-- url     : https://prove2.me/theorems/390ef164-de84-5d09-93aa-e29440e0f8a1
-- title:
--   KA: continuous untwist
-- statement:
--   The KA construction uses the continuous untwist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnramifiedAwayFromLOfTwistedShapiroLimit.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnramifiedAwayFromLOfTwistedShapiroLimit.lean#L27-L41

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_49.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ShiftedCocycleLimitIntegralStatement
import Definitions.hex_d1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedAwayFromLOfTwistedShapiroLimit
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.KA
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem GlobalTheory.KA.continuous_untwist {W : R2 Ω l} {θ : G ℚ Ω →* (Qbar l)ˣ} (hW : Continuous W) (hθ : Continuous θ) :
    Continuous (untwist W θ) := by sorry
