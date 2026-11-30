-- Prove2me | solution 1 for Formalism.L2.Pj.nval_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:13:25.082646+00:00
-- url     : https://prove2.me/submissions/e77052b8-cd01-4e8b-a450-e709ce785b5b

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_7d.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtendedPointBaseChange
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_9b.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormalizedValuationMul
import Theorems.hex_04.hex_de.Thm_P2M_Formalism_L2_Pj_vV_inv__f842f91cf355
import Theorems.hex_57.hex_68.Thm_P2M_Formalism_L2_Pj_vV_pow__1cf8cd8cc125
import Theorems.hex_a4.hex_bc.Thm_Formalism_L2_Pj_nval_of_ne
import Theorems.hex_87.hex_1d.Thm_Formalism_L2_Pj_nval_zero
import Theorems.hex_59.hex_72.Thm_Formalism_L2_Pj_vV_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
variable {T : CDVR}
namespace Formalism.L2.Pj
theorem _root_.solution {e : ℕ} (he : 0 < e) (a b : T.Fr) (hb : b ≠ 0) (k : ℕ) :
    nval T.V 1 (a * (b⁻¹) ^ k) = (e : EReal) * (nval T.V e a - (k : EReal) * nval T.V e b) := by
  rw [nval_of_ne hb]
  by_cases ha : a = 0
  · subst ha
    rw [zero_mul, nval_zero, nval_zero]
    have hk : (k : EReal) * (((vV T.V b : ℝ) / e : ℝ) : EReal) = ((k * ((vV T.V b : ℝ) / e) : ℝ) : EReal) := by
      norm_cast
    rw [hk, EReal.top_sub_coe, EReal.mul_top_of_pos (by exact_mod_cast he)]
  · have hab : a * (b⁻¹) ^ k ≠ 0 := mul_ne_zero ha (pow_ne_zero k (inv_ne_zero hb))
    rw [nval_of_ne hab, nval_of_ne ha, vV_mul ha (pow_ne_zero k (inv_ne_zero hb)), vV_pow' (inv_ne_zero hb),
      vV_inv' hb]
    have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    have : (((vV T.V a : ℤ) + (k : ℤ) * -vV T.V b : ℤ) : ℝ) / ((1 : ℕ) : ℝ) =
        (e : ℝ) * ((vV T.V a : ℝ) / e - k * ((vV T.V b : ℝ) / e)) := by
      push_cast; field_simp; ring
    rw [this]
    norm_cast
end Formalism.L2.Pj
