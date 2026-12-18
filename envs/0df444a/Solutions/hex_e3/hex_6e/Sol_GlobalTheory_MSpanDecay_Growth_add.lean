-- Prove2me | solution 1 for GlobalTheory.MSpanDecay.Growth.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:27:23.792355+00:00
-- url     : https://prove2.me/submissions/6e066b2f-830c-4f8d-84e9-644193b9d2b1

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_fd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WordAppendSingle
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ac.hex_e6.Thm_GlobalTheory_AdelicU_one_le_height
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_67.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LieAlgebraExponentialFamilies_one_le_height
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_25.hex_2c.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_height
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.MSpanDecay
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.MSpanDecay
namespace Growth
theorem _root_.solution {F G : GA E a → ℂ} (hF : Growth F) (hG : Growth G) : Growth (F + G) := fun g => by
  obtain ⟨C, N, h⟩ := hF g
  obtain ⟨C', N', h'⟩ := hG g
  refine ⟨|C| + |C'|, max N N', fun y => ?_⟩
  have h1 := one_le_height y
  have p1 : height y ^ N ≤ height y ^ max N N' := pow_le_pow_right₀ h1 (le_max_left _ _)
  have p2 : height y ^ N' ≤ height y ^ max N N' := pow_le_pow_right₀ h1 (le_max_right _ _)
  have q : 0 ≤ height y ^ N := by positivity
  have q' : 0 ≤ height y ^ N' := by positivity
  calc ‖(F + G) (g * infGL E a y)‖ ≤ ‖F (g * infGL E a y)‖ + ‖G (g * infGL E a y)‖ := norm_add_le _ _
    _ ≤ C * height y ^ N + C' * height y ^ N' := add_le_add (h y) (h' y)
    _ ≤ |C| * height y ^ max N N' + |C'| * height y ^ max N N' := by
        exact add_le_add ((mul_le_mul_of_nonneg_right (le_abs_self C) q).trans
            (mul_le_mul_of_nonneg_left p1 (abs_nonneg C))) ((mul_le_mul_of_nonneg_right (le_abs_self C') q').trans
            (mul_le_mul_of_nonneg_left p2 (abs_nonneg C')))
    _ = (|C| + |C'|) * height y ^ max N N' := by ring
end Growth
end GlobalTheory.MSpanDecay
