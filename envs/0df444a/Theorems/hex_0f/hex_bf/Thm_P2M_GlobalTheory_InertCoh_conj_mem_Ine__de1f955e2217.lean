-- Prove2me | Theorems.hex_0f.hex_bf.Thm_P2M_GlobalTheory_InertCoh_conj_mem_Ine__de1f955e2217
-- name    : P2M_GlobalTheory_InertCoh_conj_mem_Ine__de1f955e2217
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T12:58:30.250943+00:00
-- url     : https://prove2.me/theorems/0fbf617b-c66c-5cdb-8b73-7d90c7bc1408
-- title:
--   P2 M Global Theory Inert Coh conj mem Ine  de1f955e2217: P2 M Global Theory Inert Coh conj mem Ine  de1f955e2217
-- statement:
--   The P2 M Global Theory Inert Coh conj mem Ine  de1f955e2217 construction uses the P2 M Global Theory Inert Coh conj mem Ine  de1f955e2217 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ShiftedCocycleLimitIntegral.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ShiftedCocycleLimitIntegral.lean#L59-L62

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_1d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTorsionQuotientConjInvariantDecomposition
import Definitions.hex_c3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCoc
import Definitions.hex_03.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormCompatibleSystemFrobeniusEqZeroStatement
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryOfPadicAlgClUniformApproxStatement
import Definitions.hex_c2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralCoboundaryWildInertiaAwayFromLStatement
import Definitions.hex_0c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaCocycleEqZeroOfVanishWildTameGeneratorStatement
import Definitions.hex_c5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FgInertiaCocyclesModCoboundariesCoefRingStatement
import Definitions.hex_48.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ShiftedCocycleLimitIntegral
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_c4.hex_b0.Thm_P2M_GlobalTheory_Cut_ShaBound_conj_mem_Ine__f7a5ffc57e86

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
open GlobalTheory GlobalTheory.InertCoh
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_InertCoh_conj_mem_Ine__de1f955e2217 {B : ValuationSubring Ω} {φ s : G ℚ Ω} (hφ : φ ∈ Dec (F := ℚ) B)
    (hs : s ∈ Ine (F := ℚ) B) : φ⁻¹ * s * φ ∈ Ine (F := ℚ) B := by sorry

alias «GlobalTheory».«InertCoh».«conj_mem_Ine'» := P2M_GlobalTheory_InertCoh_conj_mem_Ine__de1f955e2217
