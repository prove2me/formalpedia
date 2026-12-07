-- Prove2me | solution 2 for Formalism.L2.Herm.FullTiedS.base_model_level_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:44:27.420866+00:00
-- url     : https://prove2.me/submissions/dab48b98-759e-4c12-842d-b51b7fee0610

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
