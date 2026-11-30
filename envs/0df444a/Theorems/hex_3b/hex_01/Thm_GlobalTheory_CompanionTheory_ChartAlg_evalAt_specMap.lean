-- Prove2me | Theorems.hex_3b.hex_01.Thm_GlobalTheory_CompanionTheory_ChartAlg_evalAt_specMap
-- name    : GlobalTheory.CompanionTheory.ChartAlg.evalAt_specMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:34:37.610629+00:00
-- url     : https://prove2.me/theorems/3b0194c6-a883-59e4-ac50-f83fc8ed8cff
-- title:
--   Chart Alg: eval At spec Map
-- statement:
--   The Chart Alg construction uses the eval At spec Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L329-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L329-L337

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartAlg
variable {O : Type} [CommRing O] {X : Scheme.{0}} {V : X.Opens}

theorem GlobalTheory.CompanionTheory.ChartAlg.evalAt_specMap (hV : IsAffineOpen V) {B : Type} [CommRing B] (g : Γ(X, V) →+* B)
    (y : Spec (CommRingCat.of B) ⟶ X) (e : y = Spec.map (CommRingCat.ofHom g) ≫ hV.fromSpec)
    (h : ⊤ ≤ y ⁻¹ᵁ V) : GlobalTheory.Cris.evalAt y V h = g := by sorry
