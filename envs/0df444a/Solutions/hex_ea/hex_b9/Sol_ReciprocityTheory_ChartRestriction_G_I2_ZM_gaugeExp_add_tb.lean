-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.gaugeExp_add_tb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:07:16.792428+00:00
-- url     : https://prove2.me/submissions/8f1ae92a-3486-4d20-880d-b5e4b166f749

import Definitions.hex_c7.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealSpan
import Definitions.hex_66.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddLattice
import Theorems.hex_31.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_z_of_K
import Theorems.hex_0d.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_sum_im_coord_mul
import Theorems.hex_c3.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_I2_Hf_conj
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
namespace ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
private theorem Hf_real_combination_left_im {κ : Type} [Fintype κ] (γ : Vsp X.dim) (r : κ → ℝ) (w : κ → Vsp X.dim) :
    (Hf (∑ k, r k • w k) γ).im = ∑ k, r k * (Hf (w k) γ).im := by
  simp [Hf, Complex.im_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
end ZM
end
end ReciprocityTheory.ChartRestriction.G.I2
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2.ZM
theorem _root_.solution (hI : IsSplit P I) (γ v : Vsp X.dim) (t : Fin (Module.finrank ℝ (IR I)) → ℝ) :
    gaugeExp I γ (v + tb hI t) = gaugeExp I γ v -
      2 * Real.pi * Complex.I * ∑ i, ((Hf γ ((Ib hI i : IR I) : Vsp X.dim)).im : ℂ) * (t i : ℂ) := by
  have hmem : tb hI t ∈ IR I :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Ib hI i).2)
  have hzadd : ∀ k (x y : Vsp X.dim), z (IR I) k (x + y) = z (IR I) k x + z (IR I) k y := by
    intro k x y
    simp [z, Hf, add_mul, Finset.sum_add_distrib]
  have hcs : ∀ (r : ℝ) (x : Vsp X.dim), ((r : ℂ) • x) = r • x := by
    intro r x
    ext i
    simp [Complex.real_smul]
  have hp1 : ∀ w ∈ IR I, p1 (IR I) w = w := by
    intro w hw
    have hexp := congrArg Subtype.val ((ob (IR I)).sum_repr' ⟨w, hw⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] at hexp
    simp only [p1]
    conv_rhs => rw [← hexp]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [z_of_K hI k hw, hcs]
    all_goals rfl
  have hp1add : ∀ x y : Vsp X.dim, p1 (IR I) (x + y) = p1 (IR I) x + p1 (IR I) y := by
    intro x y
    simp only [p1, hzadd, add_smul, Finset.sum_add_distrib]
  have hp2 : p2 (IR I) (v + tb hI t) = p2 (IR I) v := by
    simp only [p2, hp1add, hp1 _ hmem]
    abel
  have him : (Hf γ (tb hI t)).im = ∑ i, (Hf γ ((Ib hI i : IR I) : Vsp X.dim)).im * t i := by
    rw [Hf_conj (tb hI t) γ, Complex.conj_im]
    simp only [tb]
    rw [Hf_real_combination_left_im, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Hf_conj γ ((Ib hI i : IR I) : Vsp X.dim), Complex.conj_im]
    ring
  have hsplit : ∑ k, ((z (IR I) k γ).im : ℂ) * z (IR I) k (v + tb hI t) =
      ∑ k, ((z (IR I) k γ).im : ℂ) * z (IR I) k v + ((Hf γ (tb hI t)).im : ℂ) := by
    rw [← sum_im_coord_mul hI γ hmem, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hzadd, mul_add]
  unfold gaugeExp
  rw [hp2, hsplit, him]
  push_cast
  ring
end ReciprocityTheory.ChartRestriction.G.I2.ZM
