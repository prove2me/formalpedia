-- Prove2me | Theorems.hex_1b.hex_04.Thm_GlobalTheory_KZGlobAsm_inv_pow_val_mem
-- name    : GlobalTheory.KZGlobAsm.inv_pow_val_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T14:50:15.965367+00:00
-- url     : https://prove2.me/theorems/1b04437a-7f86-5350-a26b-3f50e7c841b4
-- title:
--   KZGlob Asm: inv pow val mem
-- statement:
--   The KZGlob Asm construction uses the inv pow val mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GlobOfShapiroSystem.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GlobOfShapiroSystem.lean#L22-L24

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
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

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

theorem GlobalTheory.KZGlobAsm.inv_pow_val_mem (l : ℕ) [Fact l.Prime] (c : Coef l) (e r : ℕ) (x : (ZMod (l ^ r))ˣ) :
    ((((x : ZMod (l ^ r)).val : ℕ) : Qbar l) ^ e)⁻¹ ∈ c.O := by sorry
