-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isSmallH_pow_1d812c94713e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:26:45.42498+00:00
-- url     : https://prove2.me/submissions/f433936c-6f1f-43f3-a0c4-6aaf2e57b22c

import Mathlib
import Definitions.hex_93.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionsNonzero
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
import Theorems.hex_62.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_pow_mem_chartLat_898e2fb78f1f
import Theorems.hex_4f.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isSmallH_one_6dd9d9047d9d
import Theorems.hex_59.hex_50.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isSmallH_mul_6c20258172db

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionsNonzero
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionsNonzero
theorem _root_.solution {y : (Σ k, ι k) → Ω} {A : HermLine ι} {w : Ω} (hw : w ∈ chartLat y A.a 1)
    (hs : IsSmallH (mCoordIdeal y) y A 1 w) : ∀ j : ℕ, IsSmallH (mCoordIdeal y) y A j (w ^ j)
  | 0 => by rw [pow_zero]; exact isSmallH_one y A
  | j + 1 => by
    rw [pow_succ]
    exact isSmallH_mul (pow_mem_chartLat hw j) hw (solution hw hs j) hs
end GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionsNonzero
