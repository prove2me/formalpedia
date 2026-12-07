-- Prove2me | Theorems.hex_0b.hex_5d.Thm_GlobalTheory_SemiMean_isMulRightInvariant_semi
-- name    : GlobalTheory.SemiMean.isMulRightInvariant_semi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:26:29.908899+00:00
-- url     : https://prove2.me/theorems/0b5d8ac7-105e-5555-97d8-d5edea6e1b69
-- title:
--   Semi Mean: is Mul Right Invariant semi
-- statement:
--   The Semi Mean construction uses the is Mul Right Invariant semi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMulRightInvariantSemi.lean#L52-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMulRightInvariantSemi.lean#L52-L73

import Mathlib
import Definitions.hex_87.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SemidirectHaarMeasureFundamentalDomain
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_0d.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocompactLatticeUnitCovolume
import Definitions.hex_0f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantSemi
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Unf.SemiFd
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.SemiMean
variable {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [SecondCountableTopology K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

theorem GlobalTheory.SemiMean.isMulRightInvariant_semi (N : Subgroup G) (s : K →* G) (hN : IsClosed (N : Set G)) (hs : Continuous s)
    (hc : ∀ n ∈ N, ∀ h, s h * n * (s h)⁻¹ ∈ N) (μ : Measure K) (ν : Measure N) [SFinite μ] [SFinite ν]
    [μ.IsMulRightInvariant] [ν.IsMulRightInvariant] : ((μ.prod ν).map (semiMap N s)).IsMulRightInvariant := by sorry
