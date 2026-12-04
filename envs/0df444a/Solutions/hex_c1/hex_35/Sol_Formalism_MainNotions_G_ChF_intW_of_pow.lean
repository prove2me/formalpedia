-- Prove2me | solution 1 for Formalism.MainNotions.G.ChF.intW_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:09:52.508838+00:00
-- url     : https://prove2.me/submissions/dc2cbd88-161f-4d2a-b2ce-0602a8ef7a9b

import Definitions.hex_1f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypTwA
import Definitions.hex_b7.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypVin
import Definitions.hex_df.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_IntWOfPow
import Theorems.hex_d9.hex_d5.Thm_Formalism_GM_DimensionMonotonicity_GlW_pow_mem
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChF
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PValIntN
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainNotions.G.ChF
theorem _root_.solution (w : D.what₂.places.Pl) (r : D.what₂.LL) (k : ℕ) (hk : 0 < k) (h1 : r ^ k ∈ intW D.what₂.places w)
    (h2 : (r ^ k)⁻¹ ∈ intW D.what₂.places w) : r ∈ intW D.what₂.places w ∧ r⁻¹ ∈ intW D.what₂.places w := by
  by_cases hr0 : r = 0
  · subst hr0
    exact ⟨Subring.zero_mem _, by rw [_root_.inv_zero]; exact Subring.zero_mem _⟩
  have hd : r ∈ intW D.what₂.places w ∨ r⁻¹ ∈ intW D.what₂.places w := by
    by_contra hcon
    rw [not_or] at hcon
    have a1 : D.what₂.places.val w r < 0 := not_le.1 hcon.1
    have a2 : D.what₂.places.val w r⁻¹ < 0 := not_le.1 hcon.2
    have a3 : D.what₂.places.val w r + D.what₂.places.val w r⁻¹ < 0 := Left.add_neg_of_neg_of_nonpos a1 a2.le
    rw [← AddValuation.map_mul, mul_inv_cancel₀ hr0, AddValuation.map_one] at a3
    exact lt_irrefl _ a3
  have e1 : r⁻¹ = r ^ (k - 1) * (r ^ k)⁻¹ := by
    have : r ^ k = r ^ (k - 1) * r := pow_sub_one_mul hk.ne' r |>.symm
    rw [this, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr0), one_mul]
  have e2 : r = (r⁻¹) ^ (k - 1) * r ^ k := by
    have : r ^ k = r ^ (k - 1) * r := pow_sub_one_mul hk.ne' r |>.symm
    rw [this, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr0), one_mul]
  rcases hd with h | h
  · exact ⟨h, by rw [e1]; exact Subring.mul_mem _ (Subring.pow_mem _ h _) h2⟩
  · exact ⟨by rw [e2]; exact Subring.mul_mem _ (Subring.pow_mem _ h _) h1, h⟩
end Formalism.MainNotions.G.ChF
