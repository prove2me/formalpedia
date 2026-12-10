-- Prove2me | Theorems.hex_34.hex_b4.Thm_UpperTheory_Lit_Rallis_T_weighted_integral_mem_span_of_finiteDimensional_orbit
-- name    : UpperTheory.Lit.Rallis.T.weighted_integral_mem_span_of_finiteDimensional_orbit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:36:06.085972+00:00
-- url     : https://prove2.me/theorems/34b4190a-cc2d-5330-a791-1c8e4a2fd84f
-- title:
--   T: weighted integral mem span of finite Dimensional orbit
-- statement:
--   The T construction uses the weighted integral mem span of finite Dimensional orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RallisInnerProduct/ThetaFunApproxByFockVectorsOfCartanInvolutions.lean#L463-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RallisInnerProduct/ThetaFunApproxByFockVectorsOfCartanInvolutions.lean#L463-L464

import Mathlib
import Definitions.hex_9a.hex_2c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RallisInnerProduct_ExistsCommonLevelSobolevBoundWeilCompact
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SobContId
import Definitions.hex_9c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsOverVacuaDenseThetaFunctions
import Definitions.hex_87.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockOfVac
import Definitions.hex_5d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsONBasis
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilSectionDegeneratePrincipalSeriesLaw
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_46.hex_73.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RallisInnerProduct_ThetaFunApproxByFockVectorsOfCartanInvolutions
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory

theorem UpperTheory.Lit.Rallis.T.weighted_integral_mem_span_of_finiteDimensional_orbit : ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [OpensMeasurableSpace K] (ν : Measure K) [IsFiniteMeasure ν] (Y : Type) (ρ : K → Y → ℂ) (e : K → ℂ), Continuous e → FiniteDimensional ℂ (Submodule.span ℂ (Set.range ρ)) → (∀ y, Continuous fun k => ρ k y) → (fun y => ∫ k, e k * ρ k y ∂ν) ∈ Submodule.span ℂ (Set.range ρ) ∧ ∀ Λ : (Y → ℂ) → ℂ, (∀ f ∈ Submodule.span ℂ (Set.range ρ), ∀ f' ∈ Submodule.span ℂ (Set.range ρ), Λ (f + f') = Λ f + Λ f') → (∀ (c : ℂ), ∀ f ∈ Submodule.span ℂ (Set.range ρ), Λ (c • f) = c * Λ f) → Λ (fun y => ∫ k, e k * ρ k y ∂ν) = ∫ k, e k * Λ (ρ k) ∂ν := by sorry
