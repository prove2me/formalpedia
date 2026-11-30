-- Prove2me | solution 1 for GlobalTheory.DGamCoprime.f_mul_m_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:23:37.470556+00:00
-- url     : https://prove2.me/submissions/a75860aa-9d1d-4c6f-83fe-6f24d3c1bb2f

import Mathlib
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardFiniteSubgroupGLIntDvd
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_82.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DGamCoprime
import Theorems.hex_74.hex_49.Thm_GlobalTheory_DGamCoprime_one_le_L
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
open GlobalTheory GlobalTheory.DGamCoprime
variable {D : D7} (L : SizeData₂ D)
namespace GlobalTheory.DGamCoprime
theorem _root_.solution (h : SizeKRel L) : D.R.f * D.R.m ≤ D.R.k := by
  have h1 := h.1
  have hx := L.sc.one_lt_alt.le
  have he := L.sc.eps_pos
  have a1 : 1 ≤ L.sc.x ^ szTh L := Real.one_le_rpow hx (by unfold szTh; positivity)
  have a2 : 1 ≤ L.sc.x ^ L.sc.eps := Real.one_le_rpow hx he.le
  have a3 := one_le_L L
  have hm : (1 : ℝ) ≤ D.R.m := by exact_mod_cast (le_trans (by norm_num) D.R.two_le_m)
  have a4 : (D.R.m : ℝ) ≤ (D.R.m : ℝ) ^ 5 := le_self_pow₀ hm (by norm_num)
  have hf : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
  have key : (1 : ℝ) * D.R.m * D.R.f * 1 * 1 ≤
      L.sc.x ^ szTh L * (D.R.m : ℝ) ^ 5 * D.R.f * L.sc.L * L.sc.x ^ L.sc.eps := by
    gcongr
  have : ((D.R.f * D.R.m : ℕ) : ℝ) ≤ D.R.k := by push_cast; linarith
  exact_mod_cast this
end GlobalTheory.DGamCoprime
