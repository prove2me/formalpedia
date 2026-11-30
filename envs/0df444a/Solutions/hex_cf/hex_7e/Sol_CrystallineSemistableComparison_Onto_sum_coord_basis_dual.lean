-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.sum_coord_basis_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:19:04.012806+00:00
-- url     : https://prove2.me/submissions/fbdb2ac4-4408-4c46-90df-0c78b4ee1263

import Mathlib
import Definitions.hex_8e.hex_3b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_SumCoordBasisDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution {K C V : Type*} [Field K] [CommRing C] [AddCommGroup V] [Module K V] (κ : K →+* C) (h : Module.Dual K V →+ C) (l : ∀ (k : K) φ, h (k • φ) = κ k * h φ) {m : ℕ} (b : Module.Basis (Fin m) K V) (F : Module.Dual K V) : ∑ s, h (b.coord s) * κ (F (b s)) = h F := by
  conv_rhs => rw [← b.sum_dual_apply_smul_coord F]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [l, mul_comm]
end CrystallineSemistableComparison.Onto
