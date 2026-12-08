-- Prove2me | solution 3 for Formalism.L2.Herm.FullTiedS.base_model_level_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:09:08.987233+00:00
-- url     : https://prove2.me/submissions/cb99fade-2e7c-428e-8b73-c3c3e14323e7

import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_d8.hex_bc.Def_Formalism_LocalToGlobal_HermitianColumns_BaseModelLevelEq
import Definitions.hex_b0.hex_ea.Def_Formalism_LocalToGlobal_HermitianColumns_FullSym
import Theorems.hex_b8.hex_b5.Thm_Formalism_L2_Herm_FullTied_base_model_level_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution {D : D7} (X : FullTiedS D) : X.to0.lev0 = X.base.lev0 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold X.to0.lev0; try unfold X.base.lev0; first | rfl | ring | abel | norm_num | simp_all | grind)
