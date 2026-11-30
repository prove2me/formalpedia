-- Prove2me | Theorems.hex_18.hex_9a.Thm_GroundTheory_Automorphic_RightCosetSpace_coeFn_compactSupportToL1
-- name    : GroundTheory.Automorphic.RightCosetSpace.coeFn_compactSupportToL1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:11:53.220105+00:00
-- url     : https://prove2.me/theorems/189a481d-d808-5689-8208-81fd43ee6932
-- title:
--   Right Coset Space: coe Fn compact Support To L1
-- statement:
--   The Right Coset Space construction uses the coe Fn compact Support To L1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientKernel.lean#L139-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientKernel.lean#L139-L141

import Mathlib
import Definitions.hex_67.hex_a7.Def_GroundTheory_AutomorphicForms_QuotientRightRegular
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal InnerProductSpace ComplexConjugate Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] (Γ : Subgroup G)
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [DiscreteTopology Γ]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
variable [CompactSpace (RightCosetSpace Γ)]
omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

theorem GroundTheory.Automorphic.RightCosetSpace.coeFn_compactSupportToL1 (f : CompactlySupportedContinuousMap G ℂ) :
    (UnitaryRep.ccToL1 μ f : G → ℂ) =ᵐ[μ] f := by sorry
