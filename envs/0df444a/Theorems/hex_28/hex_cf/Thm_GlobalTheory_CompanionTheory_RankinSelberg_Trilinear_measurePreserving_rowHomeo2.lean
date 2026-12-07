-- Prove2me | Theorems.hex_28.hex_cf.Thm_GlobalTheory_CompanionTheory_RankinSelberg_Trilinear_measurePreserving_rowHomeo2
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.Trilinear.measurePreserving_rowHomeo2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:10.971817+00:00
-- url     : https://prove2.me/theorems/28cf406c-2bea-544f-9f30-d34555fabe5f
-- title:
--   Trilinear: measure Preserving row Homeo2
-- statement:
--   The Trilinear construction uses the measure Preserving row Homeo2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergSixthOfEarlier.lean#L216-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergSixthOfEarlier.lean#L216-L218

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_4a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergSixthOfEarlier
import Theorems.hex_6b.hex_99.Thm_GroundTheory_Automorphic_GodementSectionLocal_isClopen_box
import Theorems.hex_1b.hex_07.Thm_GroundTheory_Automorphic_GodementSectionLocal_isCompact_box
import Theorems.hex_bc.hex_cb.Thm_GroundTheory_Automorphic_GodementSectionLocal_localZeta_mul_right
import Theorems.hex_43.hex_2e.Thm_GroundTheory_Automorphic_GodementSectionLocal_mem_box
import Theorems.hex_e5.hex_da.Thm_GroundTheory_Automorphic_GodementSectionLocal_modPow_add
import Theorems.hex_cd.hex_a8.Thm_GroundTheory_Automorphic_GodementSectionLocal_modPow_mul
import Theorems.hex_f9.hex_06.Thm_GroundTheory_Automorphic_GodementSectionLocal_vecMul_zero_cons
import Theorems.hex_65.hex_5c.Thm_GroundTheory_Automorphic_Measures_isCompact_box
import Theorems.hex_54.hex_e2.Thm_GroundTheory_Automorphic_Measures_mem_box

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL mem_integralGL_iff)
open GroundTheory.Automorphic.GodementSectionLocal (box mem_box isCompact_box isClopen_box modPow modPow_mul modPow_add schwartzBruhat2 slice localSection localZeta_mul_right vecMul_zero_cons)
open scoped ValuativeRel ENNReal ComplexConjugate
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.Trilinear
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RankinSelberg.Trilinear.measurePreserving_rowHomeo2 (ψ : AddChar F Circle) {κ : GL (Fin 2) F} (hκ : κ ∈ integralGL F 2) :
    MeasurePreserving (rowHomeo2 κ) ((m2 ψ).prod (m2 ψ)) ((m2 ψ).prod (m2 ψ)) := by sorry
