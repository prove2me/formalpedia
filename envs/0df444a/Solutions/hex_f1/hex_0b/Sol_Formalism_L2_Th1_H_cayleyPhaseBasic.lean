-- Prove2me | solution 1 for Formalism.L2.Th1.H.cayleyPhaseBasic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T12:31:37.259881+00:00
-- url     : https://prove2.me/submissions/d6491375-cc4d-469f-9db6-be55f9226dae

import Definitions.hex_d1.hex_0c.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_UnitaryConstant
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_09.hex_88.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyPhaseQuadratic
import Theorems.hex_cf.hex_26.Thm_Formalism_L2_Th1_H_ud_skew
import Theorems.hex_11.hex_20.Thm_Formalism_L2_Th1_H_ud_re
import Theorems.hex_73.hex_c7.Thm_Formalism_L2_Th1_H_ud_norm
import Theorems.hex_e7.hex_fa.Thm_Formalism_L2_Th1_H_ud_phi_wd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
namespace Formalism.L2.Th1.H
theorem _root_.solution : PhiBasic := by
  intro V _ _ H Λ α δ Ae h
  exact ⟨ud_skew h, ud_re h, fun x hx => ud_norm h hx, fun x hx y hy => ud_phi_wd h hx hy⟩
end Formalism.L2.Th1.H
