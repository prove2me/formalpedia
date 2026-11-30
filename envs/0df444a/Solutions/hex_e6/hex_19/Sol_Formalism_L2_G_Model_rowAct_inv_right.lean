-- Prove2me | solution 1 for Formalism.L2.G.Model.rowAct_inv_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:22:04.170677+00:00
-- url     : https://prove2.me/submissions/d70d2807-e4a6-4946-a30a-b4b5734fdb0e

import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_7a.hex_34.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MulMemRiemannRochSpaceAdd
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Theorems.hex_66.hex_98.Thm_P2M_Formalism_L2_G_Model_rowAct_one__ab955aeff59e
import Theorems.hex_c9.hex_1a.Thm_Formalism_GradedWeylDivisibility_rowActMul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
namespace Formalism.L2.G.Model
theorem _root_.solution (K : Type) [Field K] (k n : ℕ) (g : Matrix (Fin k) (Fin k) K) (hg : IsUnit g.det)
    (P : MvPolynomial (Fin k × Fin n) K) : rowAct K g (rowAct K g⁻¹ P) = P := by
  have h := rowActMul K k n g g⁻¹
  rw [Matrix.nonsing_inv_mul g hg, rowAct_one'] at h
  exact AlgHom.congr_fun h P
end Formalism.L2.G.Model
