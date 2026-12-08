-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.ChartAlg.top_le_fromSpec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:22:09.573865+00:00
-- url     : https://prove2.me/submissions/9509b4aa-137d-4246-b3d1-e4794b6d834c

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
theorem solution (hV : IsAffineOpen V) : ⊤ ≤ hV.fromSpec ⁻¹ᵁ V := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold hV.fromSpec; first | rfl | simp_all | ring | omega | grind | aesop)
