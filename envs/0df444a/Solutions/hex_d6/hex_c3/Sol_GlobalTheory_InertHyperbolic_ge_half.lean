-- Prove2me | solution 1 for GlobalTheory.InertHyperbolic.ge_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:48:20.399132+00:00
-- url     : https://prove2.me/submissions/5b922b26-8afc-47e6-b1d4-747d4922e66c

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMatrixStandardToHyperbolicInertPlace
import Theorems.hex_48.hex_27.Thm_GlobalTheory_InertHyperbolic_not_mm_one
import Theorems.hex_1a.hex_c2.Thm_GlobalTheory_InertHyperbolic_ge_inv
import Theorems.hex_95.hex_5c.Thm_Formalism_BaseCaseIdentities_OrdGE_mono
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_8d.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mono
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub
import Theorems.hex_68.hex_77.Thm_Formalism_L2_FormalSeriesBounds_VF_ge_l
import Theorems.hex_52.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_VF_ge_natCast
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.InertHyperbolic
variable {C : Type} [Field C] {V : VF C}
namespace GlobalTheory.InertHyperbolic
theorem _root_.solution (h2 : V.l ≠ 2) : V.Ge 0 (2 : C)⁻¹ := by
  refine ge_inv fun h => not_mm_one (V := V) ?_
  obtain ⟨m, hm⟩ := V.l_prime.odd_of_ne_two h2
  obtain ⟨e, he, h⟩ := mm_iff.1 h
  have : (1 : C) = V.l - m * 2 := by rw [hm]; push_cast; ring
  rw [this]
  exact mm_iff.2 ⟨min e 1, lt_min he one_pos, (VF.ge_l.mono (min_le_right _ _)).sub
    ((VF.Ge.mul_int (VF.ge_natCast m) h).mono (min_le_left _ _))⟩
end GlobalTheory.InertHyperbolic
