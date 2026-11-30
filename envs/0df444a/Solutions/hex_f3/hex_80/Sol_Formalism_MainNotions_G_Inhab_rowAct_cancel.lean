-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.rowAct_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:19:53.366662+00:00
-- url     : https://prove2.me/submissions/3e58aba2-ba39-4540-9b55-2b69c40b05e5

import Definitions.hex_5a.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLP
import Definitions.hex_8d.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataRank
import Theorems.hex_8d.hex_81.Thm_P2M_Formalism_MainNotions_G_Inhab_rowAct_one__1d9bffdda56b
import Theorems.hex_c9.hex_1a.Thm_Formalism_GradedWeylDivisibility_rowActMul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable (R K : Type) [CommRing R] [Field K] [Algebra R K]
namespace Formalism.MainNotions.G.Inhab
theorem _root_.solution (k n : ℕ) (g : Matrix (Fin k) (Fin k) K) (hg : IsUnit g.det) (F : MvPolynomial (Fin k × Fin n) K) :
    rowAct K g⁻¹ (rowAct K g F) = F := by
  have h1 := rowActMul K k n g⁻¹ g
  rw [Matrix.mul_nonsing_inv g hg, rowAct_one'] at h1
  exact congrArg (fun f : MvPolynomial (Fin k × Fin n) K →ₐ[K] MvPolynomial (Fin k × Fin n) K => f F) h1
end Formalism.MainNotions.G.Inhab
