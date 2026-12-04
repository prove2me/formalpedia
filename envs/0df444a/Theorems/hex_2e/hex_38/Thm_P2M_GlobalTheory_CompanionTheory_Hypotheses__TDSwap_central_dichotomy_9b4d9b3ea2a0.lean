-- Prove2me | Theorems.hex_2e.hex_38.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TDSwap_central_dichotomy_9b4d9b3ea2a0
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__TDSwap_central_dichotomy_9b4d9b3ea2a0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:16:09.63264+00:00
-- url     : https://prove2.me/theorems/2e381e74-c77b-54e0-a0fd-8304c8a382dc
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  TDSwap central dichotomy 9b4d9b3ea2a0: P2 M Global Theory Companion Theory Hypotheses  TDSwap central dichotomy 9b4d9b3ea2a0
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  TDSwap central dichotomy 9b4d9b3ea2a0 construction uses the P2 M Global Theory Companion Theory Hypotheses  TDSwap central dichotomy 9b4d9b3ea2a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/EqOfSubsingletonStep.lean#L91-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/EqOfSubsingletonStep.lean#L91-L130

import Mathlib
import Definitions.hex_bc.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TotallyDisjointProductIrreducible_1cc3625b64e61d10
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_ff.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCuspidalSupportIrreducibleSmoothGL
import Definitions.hex_58.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GeometricLemmaCellOneBlockSwapEquiv
import Definitions.hex_a9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalJacquetSubquotientAtMostOneNonemptyBlock
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalPairIrreducibleProduct
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_e5.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiExteriorTensorSmoothIrreducibleIsIrreducible
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_5a.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EqOfSubsingletonStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.TDSwap
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL.SupportUnique
variable {G H V Y Y' W₀ W₁ : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Y'] [Module ℂ Y'] [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__TDSwap_central_dichotomy_9b4d9b3ea2a0 {μ : Representation ℂ G V} {τ : Representation ℂ G Y} {ρ : Representation ℂ G Y'}
    (X : Subrepresentation μ) (a : X.toRepresentation.Equiv τ) (q : μ.IntertwiningMap ρ)
    (hq : ∀ v, q v = 0 ↔ v ∈ X.toSubmodule) (z : G) (hz : ∀ g, g * z = z * g) (c : ℂ)
    (hc : ∀ y, ρ z y = c • y) :
    (∃ (φ : μ.IntertwiningMap τ) (v : V), φ v ≠ 0) ∨ ∀ v, μ z v = c • v := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«TDSwap».«central_dichotomy» := P2M_GlobalTheory_CompanionTheory_Hypotheses__TDSwap_central_dichotomy_9b4d9b3ea2a0
