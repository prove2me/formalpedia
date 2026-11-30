-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.khw_layer_succ_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:26:06.732445+00:00
-- url     : https://prove2.me/submissions/09068e15-68ee-42f5-af83-3d6a2b2a24bf

import Definitions.hex_5d.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerBound
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_2f.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_BochIneq
import Definitions.hex_47.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CrossOpSlotBound
import Definitions.hex_9f.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_NcVOneDecomp
import Definitions.hex_36.hex_ae.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CrossOpEigGap
import Definitions.hex_07.hex_48.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_Numerics
import Definitions.hex_00.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_KhwEqZeroSharp
import Definitions.hex_7e.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_LayerBound
import Theorems.hex_88.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_G2_bochner_ineq
import Theorems.hex_01.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_G2_phi_Wm_position
import Theorems.hex_6e.hex_73.Thm_ReciprocityTheory_ChartRestriction_DS_G2_position_perp
import Theorems.hex_e1.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_bAct_isGlRep
import Theorems.hex_76.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_bochner_ineq
import Theorems.hex_e7.hex_44.Thm_ReciprocityTheory_ChartRestriction_DS_casimirK_khwVec
import Theorems.hex_a3.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_khw_big_weight
import Theorems.hex_d3.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_lift_layer
import Theorems.hex_6d.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_phi_Wm_position
import Theorems.hex_fd.hex_70.Thm_ReciprocityTheory_ChartRestriction_DS_position_perp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M} {lam : Fin n → ℝ}
namespace ReciprocityTheory.ChartRestriction.DS.G2
theorem _root_.solution (hE : IsGlRep E) (hU : IsInfUnitary ε E)
    (hV : IsKIrrHW ε E (lowK ε lam) V) (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hmono : StrictAnti lam) {h : ℝ} (hh : GapAtLeast ε lam h)
    (hbig : 2 * (n : ℝ) < h) (k : ℕ) {μ : Fin n → ℝ} {w : M}
    (hw : w ∈ layer ε E V (k + 1)) (hperp : ∀ u ∈ layer ε E V k, inner ℂ u w = 0)
    (hw0 : w ≠ 0) (hμ : IsKHWVec ε E μ w) :
    IsNCSum ε (k + 1) (μ - lowK ε lam) ∧
      casValK ε (lowK ε lam) + 2 * ((k : ℝ) + 1) * (h - n + 1) ≤ casValK ε μ := by
  obtain ⟨hVfd, hVk, -, -⟩ := id hV
  obtain ⟨P, hP, hP0, hPμ, hPperp⟩ := lift_layer hE hU hVfd hVk hw hperp hμ hw0
  refine ⟨khw_big_weight hE hV hP hP0 hPμ, ?_⟩
  have hposition : ∀ i κ, slice i κ P ∈ Wp ε E V := fun i =>
    position_perp hE hU hV hmono hh hbig i hP
      (fun F hF hFs => hPperp F hF (phi_Wm_position hE hU hV hc hmono hh hbig i hF hFs))
  have hb := bochner_ineq hE hU hV hmono hh hbig hP hposition
  have hcas := casimirK_khwVec ε (bAct_isGlRep hE (k + 1)) hPμ
  rw [hcas, inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal,
    ← RCLike.ofReal_pow, RCLike.re_mul_ofReal] at hb
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at hb
  change _ ≤ casValK ε μ * ‖P‖ ^ 2 at hb
  have hpos : 0 < ‖P‖ ^ 2 := pow_pos (norm_pos_iff.2 hP0) 2
  push_cast at hb
  exact le_of_mul_le_mul_right hb hpos
end ReciprocityTheory.ChartRestriction.DS.G2
