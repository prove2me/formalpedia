-- Prove2me | Theorems.hex_03.hex_92.Thm_PositivityTheory_KCo_kill
-- name    : PositivityTheory.KCo.kill
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:28:13.027894+00:00
-- url     : https://prove2.me/theorems/0392d9ad-531d-5dd9-a4c3-6cc36effc2fd
-- title:
--   KCo: kill
-- statement:
--   The KCo construction uses the kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/IndicatorMem.lean#L28-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/IndicatorMem.lean#L28-L95

import Definitions.hex_e6.hex_f0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_RightOnto
import Definitions.hex_20.hex_91.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsNhdsInvariant
import Definitions.hex_b0.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PureEqPureA
import Definitions.hex_70.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdeleCongruenceUnitCriterion
import Definitions.hex_4d.hex_b9.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_IndicatorMem
import Theorems.hex_75.hex_05.Thm_Formalism_DivisionValues_LocalCovolumeBasis_kill
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open Filter Topology NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.CompanionTheory.Ar.RT.Move

theorem PositivityTheory.KCo.kill {X : Type} [TopologicalSpace X] (N : Submodule ℂ (X → ℂ)) (Y₁ : X)
    (h : ∀ Y ≠ Y₁, ∃ m : X → ℂ, IsLocallyConstant m ∧ m Y ≠ m Y₁ ∧ ∀ Φ ∈ SB X, (fun y => (m y - m Y₁) * Φ y) ∈ N) :
    ∀ Φ ∈ SB X, Φ Y₁ = 0 → Φ ∈ N := by sorry
