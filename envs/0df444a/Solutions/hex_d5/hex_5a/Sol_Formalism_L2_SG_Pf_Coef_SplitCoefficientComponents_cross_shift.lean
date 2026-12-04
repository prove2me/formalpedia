-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.cross_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:19:15.82212+00:00
-- url     : https://prove2.me/submissions/fccd1b11-6c7b-41b9-ba08-729f4c1b578c

import Mathlib
import Definitions.hex_46.hex_8d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CornerShOfKind
import Definitions.hex_08.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CrossTranspose
import Theorems.hex_96.hex_64.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_ld_add_corner
import Theorems.hex_a2.hex_48.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_det_add_corner
import Theorems.hex_e7.hex_88.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_ld_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
variable {K K' : Type*} [CommRing K] [CommRing K'] {r : ℕ}
namespace Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
theorem _root_.solution {A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) K} (h : Cross A A') (c t : K) :
    Cross (c • A + t • Ec r) (c • A' + t • Ec r) := by
  unfold Cross at h ⊢
  rw [ld_add_corner, ld_add_corner, det_add_corner, det_add_corner, ld_smul, ld_smul, Matrix.det_smul,
    Matrix.det_smul, Fintype.card_fin]
  linear_combination c ^ r * c ^ (r + 1) * h
end Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
