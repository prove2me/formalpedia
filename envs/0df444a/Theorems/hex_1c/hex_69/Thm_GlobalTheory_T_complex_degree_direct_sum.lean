-- Prove2me | Theorems.hex_1c.hex_69.Thm_GlobalTheory_T_complex_degree_direct_sum
-- name    : GlobalTheory.T.complex_degree_direct_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:09:49.948649+00:00
-- url     : https://prove2.me/theorems/1c696122-acc3-561b-a33c-ffd2364d6924
-- title:
--   T: complex degree direct sum
-- statement:
--   The T construction uses the complex degree direct sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexDegreeDirectSumStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexDegreeDirectSumStatement.lean#L10-L11

import Mathlib
import Definitions.hex_da.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexDegreeDirectSum
import Mathlib
import Definitions.hex_88.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProd
import Definitions.hex_d0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexDegreeDirectSumStatement
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory NumberField
open Limits MonoidalCategory CartesianMonoidalCategory GlobalTheory.VB
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.complex_degree_direct_sum : ∀ (k : Type) [CommRing k] (S : Scheme.{0}) (p : S ⟶ Sp k) [IsIntegral S], IsArithVar p 1 → ∀ (E F : S.Modules) (r s : ℕ), VB.IsVB E r → VB.IsVB F s → cxDeg p (E ⊞ F) (r + s) = cxDeg p E r + cxDeg p F s := by sorry
