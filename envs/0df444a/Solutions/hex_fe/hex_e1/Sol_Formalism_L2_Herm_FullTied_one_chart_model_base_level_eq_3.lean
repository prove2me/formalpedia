-- Prove2me | solution 3 for Formalism.L2.Herm.FullTied.one_chart_model_base_level_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:15:49.69178+00:00
-- url     : https://prove2.me/submissions/aa0ce317-7373-4a52-8ae5-9eda3477c586

import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_d8.hex_bc.Def_Formalism_LocalToGlobal_HermitianColumns_BaseModelLevelEq
import Definitions.hex_b0.hex_ea.Def_Formalism_LocalToGlobal_HermitianColumns_FullSym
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
theorem solution {D : D7} (X : FullTied D) : X.toS.base.lev0 = X.base.lev0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold X.toS.base.lev0; try unfold X.base.lev0; first | rfl | simp_all | ring | omega | grind | aesop)
