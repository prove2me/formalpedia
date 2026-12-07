-- Prove2me | Theorems.hex_45.hex_23.Thm_P2M_GlobalTheory_T_nonempty_cartier_of_locally_principal__f09c32b03813
-- name    : P2M_GlobalTheory_T_nonempty_cartier_of_locally_principal__f09c32b03813
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:39:41.942019+00:00
-- url     : https://prove2.me/theorems/45239115-8cdc-51ad-bf3d-0337ee2b4cdd
-- title:
--   P2 M Global Theory T nonempty cartier of locally principal  f09c32b03813: P2 M Global Theory T nonempty cartier of locally principal  f09c32b03813
-- statement:
--   The P2 M Global Theory T nonempty cartier of locally principal  f09c32b03813 construction uses the P2 M Global Theory T nonempty cartier of locally principal  f09c32b03813 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyCartierOfLocallyPrincipalStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyCartierOfLocallyPrincipalStatement.lean#L6-L7

import Mathlib
import Definitions.hex_68.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyCartierOfLocallyPrincipal
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_4c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyCartierOfLocallyPrincipalStatement
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_nonempty_cartier_of_locally_principal__f09c32b03813 : ∀ (Y : Scheme.{0}) (I : Y.IdealSheafData), (∀ y : Y, ∃ (W : Y.affineOpens) (a : Γ(Y, W.1)), y ∈ W.1 ∧ a ∈ nonZeroDivisors Γ(Y, W.1) ∧ I.ideal W = Ideal.span {a}) → Nonempty (Cartier I) := by sorry

alias «GlobalTheory».«T».«nonempty_cartier_of_locally_principal'» := P2M_GlobalTheory_T_nonempty_cartier_of_locally_principal__f09c32b03813
