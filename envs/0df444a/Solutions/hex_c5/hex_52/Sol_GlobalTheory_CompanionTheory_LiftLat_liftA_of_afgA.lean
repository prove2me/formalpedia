-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LiftLat.liftA_of_afgA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:36:10.821447+00:00
-- url     : https://prove2.me/submissions/fe2fcc8a-d3bd-4ae9-b146-3cd4ec2fbd3d

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_7b.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsionStatement
import Definitions.hex_25.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseLimitCohomologyComparisonStatement
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_9d.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftPOfBounds
import Theorems.hex_23.hex_f6.Thm_GlobalTheory_CompanionTheory_LiftLat_bounds
import Theorems.hex_8f.hex_3a.Thm_GlobalTheory_CompanionTheory_LiftLat_liftingProperty_of_bounds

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LiftLat
namespace GlobalTheory.CompanionTheory.LiftLat
theorem _root_.solution : AfgA → LiftA := by
  intro hA O A _ _ _ _ _ I γ l s m hdv hO hL hms X q _ U 𝒱 h𝒱 j
  refine liftingProperty_of_bounds (TS γ q l s 𝒱) (l : A) s ?_ ?_ ?_ ?_ j
  · intro T
    change T.obj.pdPow (s : ℤ).toNat = ⊥
    rw [Int.toNat_natCast]
    exact T.property.1.1
  · intro r T x h
    have e : (l : A) • x = (l : T.obj.B) * (show T.obj.B from x) := by
      rw [Algebra.smul_def, map_natCast]
    rw [e] at h
    exact T.property.1.2 _ _ h
  · intro t ht j
    exact hA γ l s m hdv hO hL hms q U 𝒱 h𝒱 0 t (by omega) (by omega) j
  · intro M M' _ _ _ _ h h'
    exact bounds hL h h'
end GlobalTheory.CompanionTheory.LiftLat
