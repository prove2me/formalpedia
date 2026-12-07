-- Prove2me | solution 2 for Formalism.MainNotions.G.ColumnFamilies.dualWeight_eq_neg_lowestWeight
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:07.87248+00:00
-- url     : https://prove2.me/submissions/2b9e419d-d77c-4fbe-bd5c-6e94f1ea0abb

import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
import Definitions.hex_7f.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_NablaDualLatticeOfIrreducibleLowestGenerated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
theorem solution {n : ℕ} (mu : Fin n → ℤ) : dualWt mu = -lowWt mu := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
