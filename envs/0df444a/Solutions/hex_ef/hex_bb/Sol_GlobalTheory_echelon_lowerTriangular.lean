-- Prove2me | solution 1 for GlobalTheory.echelon_lowerTriangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:50:12.742294+00:00
-- url     : https://prove2.me/submissions/f04e7199-e8a9-460e-97cb-c34eccbd46ee

import Mathlib
import Definitions.hex_db.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EchelonLowerTriangularOfIsUnit
import Theorems.hex_d8.hex_05.Thm_GlobalTheory_echelon_lower_triangular_of_det_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Matrix
namespace GlobalTheory
theorem _root_.solution : ∀ {K : Type} [Field K] (m : ℕ) (M : Matrix (Fin m) (Fin m) K),
    IsUnit M → ∃ (g : Matrix (Fin m) (Fin m) K) (s : Fin (m.choose 2) → K), IsUnit g ∧
      g.transpose.BlockTriangular id ∧
      ∀ i j, (g * M) i j = 0 ∨ (g * M) i j = 1 ∨ (g * M) i j ∈ Set.range s := by
  intro K _ m M hM
  have hdet : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero
  obtain ⟨g, s, hg, htri, h⟩ := echelon_lower_triangular_of_det_ne_zero m M hdet
  exact ⟨g, s, (Matrix.isUnit_iff_isUnit_det g).mpr (isUnit_iff_ne_zero.mpr hg), htri, h⟩
end GlobalTheory
