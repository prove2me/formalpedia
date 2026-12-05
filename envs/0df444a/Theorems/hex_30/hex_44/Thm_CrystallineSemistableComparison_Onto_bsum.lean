-- Prove2me | Theorems.hex_30.hex_44.Thm_CrystallineSemistableComparison_Onto_bsum
-- name    : CrystallineSemistableComparison.Onto.bsum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T22:50:41.72828+00:00
-- url     : https://prove2.me/theorems/30442a7f-4d86-55fd-8517-c560dcc4526e
-- title:
--   Onto: bsum
-- statement:
--   The Onto construction uses the bsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/ProperGenMap.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/ProperGenMap.lean#L19-L25

import Definitions.hex_3f.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_TowerRallisLemma
import Definitions.hex_98.hex_91.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_OntoLA
import Definitions.hex_8e.hex_3b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_SumCoordBasisDual
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_f1.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveCl
import Definitions.hex_f4.hex_20.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_ProperGenMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT

theorem CrystallineSemistableComparison.Onto.bsum {K C V : Type*} [Field K] [CommRing C] [AddCommGroup V] [Module K V] (κ : K →+* C)
    (f : Module.Dual K V →+ C) (hf : ∀ (k : K) φ, f (k • φ) = κ k * f φ) {m : ℕ} (b : Module.Basis (Fin m) K V)
    (F : Module.Dual K V) : ∑ s, f (b.coord s) * κ (F (b s)) = f F := by sorry
