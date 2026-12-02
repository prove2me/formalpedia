-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.cab_mem_NIp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:28:55.35818+00:00
-- url     : https://prove2.me/submissions/e961f6ff-ff5c-4d87-9acf-5653a09255f7

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SupRatioLeOfPhaseZero
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Definitions.hex_9c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelD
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
section
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E}
private theorem Hf_eq_inner_swap' {ι : Type} [Fintype ι] (v w : EuclideanSpace ℂ ι) :
    Hf v w = inner ℂ w v := by
  simp [Hf, PiLp.inner_apply, RCLike.inner_apply]
private theorem im_Hf_sum_real_smul {ι κ : Type} [Fintype ι] [Fintype κ] (x : EuclideanSpace ℂ ι) (r : κ → ℝ)
    (w : κ → EuclideanSpace ℂ ι) : (Hf x (∑ k, r k • w k)).im = ∑ k, r k * (Hf x (w k)).im := by
  rw [Hf_eq_inner_swap', sum_inner, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, RCLike.conj_ofReal, ← Hf_eq_inner_swap']
  first | simp | simp [Complex.mul_im] | rfl
private theorem sum_inner_ob_smul_e {ι : Type} [Fintype ι] (K : Submodule ℝ (EuclideanSpace ℂ ι)) (a : EuclideanSpace ℂ ι)
    (ha : a ∈ K) : ∑ i, (inner ℝ ((Col.ob K) i) (⟨a, ha⟩ : K)) • (Col.e K i) = a := by
  have h := congrArg (fun w : K => (w : EuclideanSpace ℂ ι)) ((Col.ob K).sum_repr' ⟨a, ha⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  exact h
private theorem im_Hf_eq_zero_of_z_im_eq_zero {ι : Type} [Fintype ι] {K : Submodule ℝ (EuclideanSpace ℂ ι)}
    {x : EuclideanSpace ℂ ι} (h : ∀ k, (Col.z K k x).im = 0) : ∀ a ∈ K, (Hf x a).im = 0 := by
  intro a ha
  rw [← sum_inner_ob_smul_e K a ha, im_Hf_sum_real_smul]
  exact Finset.sum_eq_zero fun k _ => by rw [show (Hf x (Col.e K k)).im = 0 from h k, mul_zero]
end
end
section
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E} {DF : ℕ} {P : Par X DF}
  {I : Submodule ℤ (Vsp X.dim)}
end
end
section
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E} {DF : ℕ} {P : Par X DF}
  {I : Submodule ℤ (Vsp X.dim)}
end
end
end ReciprocityTheory.ChartRestriction.G.I2
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E}
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution {I : Submodule ℤ (Vsp X.dim)} {γ : X.L} (h : Col.uc (IR I) (γ : Vsp X.dim) = 0) :
    γ ∈ Col.NIp X I := by
  have hk : ∀ k, (Col.z (IR I) k (γ : Vsp X.dim)).im = 0 := by
    intro k
    simp only [Col.uc] at h
    exact Fintype.linearIndependent_iff.mp (Col.ob (IR I)).orthonormal.linearIndependent
      (fun k => (Col.z (IR I) k _).im) (Subtype.ext (by simpa [Col.e] using h)) k
  have hall := im_Hf_eq_zero_of_z_im_eq_zero hk
  have h2 : (γ : Vsp X.dim) ∈ X.L ∧ ∀ a ∈ I, (Hf (γ : Vsp X.dim) a).im = 0 :=
    ⟨γ.2, fun a ha => hall a (Submodule.subset_span ha)⟩
  exact h2
end ReciprocityTheory.ChartRestriction.G.I2
