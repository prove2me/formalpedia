-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.norm_dualCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:05:30.151237+00:00
-- url     : https://prove2.me/submissions/09a819fa-dc93-466b-99f7-b208ab46d08d

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_6f.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryEuclideanModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RealCount
theorem _root_.solution (E : KMod n) (ξ : E.V →L[ℂ] ℂ) : ‖dualCoord E ξ‖ = ‖ξ‖ := by
  set r := (InnerProductSpace.toDual ℂ E.V).symm ξ with hr
  have h1 : ‖r‖ = ‖ξ‖ := (InnerProductSpace.toDual ℂ E.V).symm.norm_map ξ
  have h2 : ‖(stdOrthonormalBasis ℂ E.V).repr r‖ = ‖r‖ :=
    (stdOrthonormalBasis ℂ E.V).repr.norm_map r
  rw [← h1, ← h2, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 : (dualCoord E ξ) i = ξ (stdOrthonormalBasis ℂ E.V i) := rfl
  rw [h3, OrthonormalBasis.repr_apply_apply, ← InnerProductSpace.toDual_symm_apply (𝕜 := ℂ), ← hr,
    norm_inner_symm]
end GlobalTheory.CompanionTheory.RealCount
