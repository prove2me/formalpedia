-- Prove2me | Theorems.hex_41.hex_1a.Thm_GlobalTheory_T_complex_point_sum_over_residues
-- name    : GlobalTheory.T.complex_point_sum_over_residues
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:11:19.231108+00:00
-- url     : https://prove2.me/theorems/411ab9e9-253b-5eb0-9c12-56ae21a934f4
-- title:
--   T: complex point sum over residues
-- statement:
--   The T construction uses the complex point sum over residues property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexPointSumOverResiduesStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexPointSumOverResiduesStatement.lean#L10-L11

import Mathlib
import Definitions.hex_2f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointSumOverResidues
import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_e4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointSumOverResiduesStatement
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.complex_point_sum_over_residues : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) [Finite (k →+* ℂ)] (S : Finset X) (m : X → ℝ), (∀ x ∈ S, Finite (X.residueField x →+* ℂ)) → (∀ x : X, CharZero (X.residueField x) → m x ≠ 0 → x ∈ S) → ∑ᶠ σ : k →+* ℂ, ∑ᶠ y : CxPts p σ, m y.pt = ∑ x ∈ S, m x * (Nat.card (X.residueField x →+* ℂ) : ℝ) := by sorry
