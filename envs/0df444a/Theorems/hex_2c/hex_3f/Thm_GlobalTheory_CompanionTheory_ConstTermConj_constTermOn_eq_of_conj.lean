-- Prove2me | Theorems.hex_2c.hex_3f.Thm_GlobalTheory_CompanionTheory_ConstTermConj_constTermOn_eq_of_conj
-- name    : GlobalTheory.CompanionTheory.ConstTermConj.constTermOn_eq_of_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:01:08.238619+00:00
-- url     : https://prove2.me/theorems/2c3f5463-402e-5c6a-ad5d-21b5ebcb2d0b
-- title:
--   Const Term Conj: const Term On eq of conj
-- statement:
--   The Const Term Conj construction uses the const Term On eq of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstTermEqZeroOfFrame.lean#L23-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstTermEqZeroOfFrame.lean#L23-L47

import Mathlib
import Definitions.hex_02.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CompatibleThetaRestrictions
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_df.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfLinearIndependent
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_eb.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstTermEqZeroOfFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConstTermConj
open GlobalTheory.Cusp GlobalTheory.AutomorphicL2Unitary GlobalTheory.MixModel
variable {G : Type} [Group G] [TopologicalSpace G] {Γ N₁ N₂ : Subgroup G}
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [DiscreteTopology Γ]
  [LocallyCompactSpace N₁] [LocallyCompactSpace N₂]

theorem GlobalTheory.CompanionTheory.ConstTermConj.constTermOn_eq_of_conj {φ : G → ℂ} (hφ : LeftInv Γ φ) {γ : G} (hγ : γ ∈ Γ)
    (hN : ∀ n, n ∈ N₁ ↔ γ * n * γ⁻¹ ∈ N₂) (x : G) :
    constTermOn Γ N₂ φ x = constTermOn Γ N₁ φ (γ⁻¹ * x) := by sorry
