-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.KTy.cnt1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T11:34:07.76455+00:00
-- url     : https://prove2.me/submissions/06d9e42e-8345-4a63-badb-140823f1092b

import Definitions.hex_f3.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_LiftCommEAt
import Definitions.hex_99.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PKTypeA
import Theorems.hex_f3.hex_29.Thm_PositivityTheory_Rg_Cz_KTy_card_filter_comp
import Theorems.hex_2d.hex_ee.Thm_PositivityTheory_Rg_Cz_lift_apply
import Theorems.hex_ce.hex_90.Thm_PositivityTheory_Rg_Cz_pm_apply
import Theorems.hex_9d.hex_d9.Thm_PositivityTheory_Rg_Cz_pm_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.Rg.Cz.lift_apply
attribute [local simp] PositivityTheory.Rg.Cz.pm_apply
attribute [local simp] PositivityTheory.Rg.Cz.pm_one



set_option autoImplicit false
noncomputable section
open Formalism.REAL Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
open PositivityTheory.Rg.Cz.KTy
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable (nu : ι → Fin n → ℕ) (H : Finset ι)
namespace PositivityTheory.Rg.Cz.KTy
theorem _root_.solution (τ : ι) (i : Fin n) :
    (Finset.univ.filter fun k => tl H k = τ ∧ rI H k = i).card = if τ ∈ H then (i : ℕ) else 0 := by
  refine (card_filter_comp (eP H n) (fun x => (x.1 : ι) = τ ∧ x.2.1 = i)).trans ?_
  rw [Finset.card_filter, Fintype.sum_sigma]
  simp only [Fintype.sum_sigma]
  rw [Finset.sum_congr rfl (g := fun x : H => if (x : ι) = τ then (i : ℕ) else 0) (fun x _ => ?_)]
  · rw [Finset.sum_coe_sort H (fun x => if x = τ then (i : ℕ) else 0), Finset.sum_ite_eq']
  · by_cases h : (x : ι) = τ
    · simp [h]
    · simp [h]
end PositivityTheory.Rg.Cz.KTy
