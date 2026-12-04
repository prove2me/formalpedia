-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTieEta.fieldDict_of_eta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:31:10.273485+00:00
-- url     : https://prove2.me/submissions/6e6b84bd-117c-4f6e-a25a-fc08a5c827a5

import Mathlib
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieFD
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_4b.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlpBoundHolds
import Definitions.hex_61.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieEta
import Theorems.hex_7d.hex_4e.Thm_Formalism_L2_SG_Pf_AlTieEta_euler_product_of_eta
import Theorems.hex_d3.hex_35.Thm_Formalism_L2_SG_Pf_AlTieEta_t_factor_product_of_eta
import Theorems.hex_26.hex_73.Thm_Formalism_L2_SG_Pf_AlTieFD_discriminant_sq_relation
import Theorems.hex_d1.hex_99.Thm_Formalism_L2_SG_Pf_AlTieFD_field_dictionary_of_leaves


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTieEta
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.AlTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.AlTieEta
theorem _root_.solution (hη : EtaF X) (u u' : D.what₂.Word) : Formalism.L2.SG.Pf.NcVal.FieldDict X u u' :=
  Formalism.L2.SG.Pf.AlTieFD.field_dictionary_of_leaves X u u' (euler_product_of_eta X hη) (t_factor_product_of_eta X hη u) Formalism.L2.SG.Pf.AlTieFD.discriminant_sq_relation
end Formalism.L2.SG.Pf.AlTieEta
