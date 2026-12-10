-- Prove2me | solution 1 for GlobalTheory.PDForm.divPowerCompatTwoFormDerivative_wedge_of_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T09:48:34.153965+00:00
-- url     : https://prove2.me/submissions/4eccda77-3c09-4b60-b416-b05786d00934

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_5c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonRelationsRespectCup
import Theorems.hex_05.hex_52.Thm_GlobalTheory_PDForm_kwedge_mk
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_d8.hex_a7.Thm_GlobalTheory_SS_ArcInf_TwoVar_rel
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm
variable {R : Type} [CommRing R] {B : Type} [CommRing B] [Algebra R B] {J : Ideal B} (δ : DividedPowers J)
namespace GlobalTheory.PDForm
theorem _root_.solution {x y : K1 R δ} (hx : kd1 R δ x = 0) (hy : kd1 R δ y = 0) : kd2 R δ (kwedge R δ x y) = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [divPowerCompatOneFormDerivative_mk, Submodule.Quotient.mk_eq_zero, mem_divPowerCompatFormRelSubmodule_two_iff, coe_dOne] at hx hy
  rw [kwedge_mk, divPowerCompatTwoFormDerivative_mk, Submodule.Quotient.mk_eq_zero]
  change dDR R B (ι1 x * ι1 y) ∈ rel R δ
  rw [dDR_mul, sgn_ι, neg_mul]
  exact add_mem (neg_mem (Ideal.mul_mem_left _ _ hy)) (mul_ι_mem_rel δ hx y)
end GlobalTheory.PDForm
