-- Prove2me | solution 1 for Formalism.L2.Forms.embGL_glT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:19:58.900605+00:00
-- url     : https://prove2.me/submissions/285f8ab3-d107-4c73-8d06-0d705a4a1af9

import Definitions.hex_11.hex_8c.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrCl
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Definitions.hex_bf.hex_9a.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrProof
import Theorems.hex_78.hex_2d.Thm_Formalism_L2_Forms_embGL_val
import Theorems.hex_fa.hex_75.Thm_Formalism_L2_Forms_glT_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Matrix MvPolynomial
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.Forms
theorem _root_.solution (B' : Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) D.host.E) (hB' : IsUnit B'.det) (τ : D.what₂.Tau) :
    ((Formalism.MainNotions.PrimeDegreeVariant.embGL ℂ _ _ (Nm_succ D.R) (glT B' hB' τ) : GL (Fin (D.R.N D.R.m)) ℂ) : Matrix _ _ ℂ).transpose =
      (dgE B').map (embT D τ) := by
  rw [embGL_val, Matrix.transpose_reindex, Matrix.fromBlocks_transpose, glT_val, Matrix.transpose_transpose,
    Matrix.transpose_zero, Matrix.transpose_zero, Matrix.transpose_one]
  unfold dgE
  rw [Matrix.reindex_apply, Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.fromBlocks_map,
    Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _)]
end Formalism.L2.Forms
