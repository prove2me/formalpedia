-- Prove2me | Theorems.hex_1d.hex_c0.Thm_GlobalTheory_SummandJumps_twist_dual_apply
-- name    : GlobalTheory.SummandJumps.twist_dual_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:45:14.344301+00:00
-- url     : https://prove2.me/theorems/1dc061ff-8dd2-5b59-ae6c-9f41b63cf79d
-- title:
--   Summand Jumps: twist dual apply
-- statement:
--   The Summand Jumps construction uses the twist dual apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineSummandAndDualFromInverseCharacterTwi.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineSummandAndDualFromInverseCharacterTwi.lean#L99-L103

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_f5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EmbeddingMapsIntoGoodExtension
import Definitions.hex_5c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsOfConjugatesMem
import Definitions.hex_60.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysIffOfTwist
import Definitions.hex_e9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineBcrisBasicTheoremsProofStatement
import Definitions.hex_81.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DirectSumDeRhamCrystallineJumpsAddStatement
import Definitions.hex_07.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CycZpowCrysDRJumpStatement
import Definitions.hex_8f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NegCycPowerBlockCrysDeRhamJumpsStatement
import Definitions.hex_a2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocChiEpsU
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepresentationHomFiniteDimensionalStatement
import Definitions.hex_0d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineSummandAndDualFromInverseCharacterTwi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.SummandJumps

theorem GlobalTheory.SummandJumps.twist_dual_apply {L Γ : Type} [Field L] [Group Γ] {r : ℕ}
    (W T : Γ →* Matrix (Fin r) (Fin r) L) (χ : Γ →* Lˣ)
    (hTW : ∀ g, T g = ((χ g : Lˣ) : L) • (W g⁻¹).transpose) (g : Γ) (x : Fin r → L) :
    matRep T g x = ((χ g : Lˣ) : L) • matRep (dualM W) g x := by sorry
