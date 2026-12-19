-- Prove2me | Theorems.hex_1e.hex_ee.Thm_GlobalTheory_KA_TameLim_inv_pow_mem
-- name    : GlobalTheory.KA.TameLim.inv_pow_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T15:07:08.932649+00:00
-- url     : https://prove2.me/theorems/1eee29c2-b43c-5602-bc32-1e505b21bf36
-- title:
--   Tame Lim: inv pow mem
-- statement:
--   The Tame Lim construction uses the inv pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameClassLimitOfNormCompatibleShapiroSystem.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameClassLimitOfNormCompatibleShapiroSystem.lean#L27-L41

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapPadicIntQbarContinuous
import Definitions.hex_2e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecCauchy
import Definitions.hex_50.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormIntCastLeOfDvd
import Definitions.hex_c0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameClassLimitOfNormCompatibleShapiroSystem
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
open GlobalTheory GlobalTheory.KA GlobalTheory.KA.TameLim
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.KA.TameLim.inv_pow_mem (c : Coef l) (e k : ℕ) (h : k = 0 ∨ ¬ l ∣ k) : (((k : ℕ) : Qbar l) ^ e)⁻¹ ∈ c.O := by sorry
