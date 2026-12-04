-- Prove2me | solution 1 for GlobalTheory.PositivityModel.isNef_iff_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:59:35.214114+00:00
-- url     : https://prove2.me/submissions/138edb2f-92f9-48a7-ba70-19f72f160efa

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Theorems.hex_23.hex_5e.Thm_GlobalTheory_PositivityModel_isNef_of_isPsEff
import Theorems.hex_66.hex_e3.Thm_GlobalTheory_PositivityModel_isPsEff_iff
import Theorems.hex_04.hex_c0.Thm_GlobalTheory_CechPic_cls_dual
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_ea.hex_dc.Thm_GlobalTheory_IsBig_of_cls_eq
import Theorems.hex_fe.hex_19.Thm_GlobalTheory_IsNef_of_cls_eq
import Theorems.hex_53.hex_e4.Thm_GlobalTheory_IsPsEff_of_cls_eq
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_37.hex_fb.Thm_GlobalTheory_ProjSpace_not_isNef_dual_twistingSheaf
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_53.hex_b6.Thm_GlobalTheory_isNef_pow_iff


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.PositivityModel
variable {k : Type} [Field k] {X : Scheme.{0}} [Algebra k Γ(X, ⊤)] {H L N A : LB X}
open ProjSpace
variable (k) (D : ℕ)
namespace GlobalTheory.PositivityModel
theorem _root_.solution (n : ℤ) : IsNef k (lbZPow (O1 k 1) n) ↔ 0 ≤ n := by
  have hO := O1_isLB k 1
  have hA := isAmple_projective_O_one k 1
  refine ⟨fun h => ?_, fun h => isNef_of_isPsEff (topologicalKrullDim_eq k 1)
    ((isPsEff_iff k 0 n).2 h)⟩
  by_contra! hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by push_cast; omega⟩
  have h' : IsNef k (lbPow (dual (O1 k 1)) (m + 1)) := h.of_cls_eq (isLB_lbPow (isLB_dual hO) _)
    (by rw [cls_lbPow (isLB_dual hO), cls_dual hO, cls_lbZPow hO]; module)
  exact not_isNef_dual_twistingSheaf k ((isNef_pow_iff hA (isLB_dual hO) (by omega)).1 h')
end GlobalTheory.PositivityModel
