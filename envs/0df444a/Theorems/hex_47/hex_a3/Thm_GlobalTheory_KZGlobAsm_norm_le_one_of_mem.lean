-- Prove2me | Theorems.hex_47.hex_a3.Thm_GlobalTheory_KZGlobAsm_norm_le_one_of_mem
-- name    : GlobalTheory.KZGlobAsm.norm_le_one_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T14:53:22.257001+00:00
-- url     : https://prove2.me/theorems/47a3a752-ae69-5548-8c7f-211112046b51
-- title:
--   KZGlob Asm: norm le one of mem
-- statement:
--   The KZGlob Asm construction uses the norm le one of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GlobOfShapiroSystem.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GlobOfShapiroSystem.lean#L19-L20

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_50.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormIntCastLeOfDvd
import Definitions.hex_2e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecCauchy
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapPadicIntQbarContinuous
import Definitions.hex_41.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecApproxCocycle
import Definitions.hex_54.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCocycleOfPadicLimitOfApproxCocyclesStatement
import Definitions.hex_80.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerScalarLayerLinkOfShapiroSpecializationApprStatement
import Definitions.hex_9f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedAwayFromLOfTwistedShapiroLimitStatement
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastIsUnitPadicInt
import Definitions.hex_ef.hex_0c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherTail
import Definitions.hex_7f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastOfCoprime
import Definitions.hex_c4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlobOfShapiroSystem
import Theorems.hex_e3.hex_a3.Thm_PI_LocalEndW_norm_le_one_of_mem
import Theorems.hex_4c.hex_69.Thm_UpperTheory_Reformulated_B_Rc8_norm_le_one_of_mem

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
open GlobalTheory GlobalTheory.KZGlobAsm

theorem GlobalTheory.KZGlobAsm.norm_le_one_of_mem {l : ℕ} [Fact l.Prime] (c : Coef l) {x : Qbar l} (hx : x ∈ c.O) : ‖x‖ ≤ 1 := by sorry
