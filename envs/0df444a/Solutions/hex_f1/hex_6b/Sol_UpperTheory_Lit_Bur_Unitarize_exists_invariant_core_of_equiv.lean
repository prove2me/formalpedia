-- Prove2me | solution 1 for UpperTheory.Lit.Bur.Unitarize.exists_invariant_core_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:02:18.77801+00:00
-- url     : https://prove2.me/submissions/b4ff6f40-4da5-4baf-bca6-b8c7da960f3c

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_a0.hex_1c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_ContIrredCompactUnitaryGroupRepIsUnitarizable
import Theorems.hex_e9.hex_7a.Thm_UpperTheory_Lit_Bur_Unitarize_continuousOn_of_dual
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.Unitarize
theorem solution {G W E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (e : W ≃ₗ[ℂ] E) (r : G → Module.End ℂ W) (h1 : r 1 = 1) (hm : ∀ a b, r (a * b) = r a * r b)
    (hc : ∀ (w : W) (l : Module.Dual ℂ W), Continuous fun g => l (r g w)) :
    ∃ c : InnerProductSpace.Core ℂ W, ∀ g x y, c.inner (r g x) (r g y) = c.inner x y := by
  let A : G → W → E := fun g x => e (r g⁻¹ x)
  have hA : ∀ x, Continuous fun g => A g x := fun x => by
    rw [← continuousOn_univ]
    refine continuousOn_of_dual fun l => ?_
    have h := hc x (l ∘ₗ (e : W →ₗ[ℂ] E))
    exact (h.comp continuous_inv).continuousOn
  let F : W → W → G → ℂ := fun x y g => ⟪A g x, A g y⟫_ℂ
  have hF : ∀ x y, Continuous (F x y) := fun x y => (hA x).inner (hA y)
  have hI : ∀ x y, Integrable (F x y) μ := fun x y =>
    (hF x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hxx : ∀ x, ∫ g, F x x g ∂μ = ((∫ g, ‖A g x‖ ^ 2 ∂μ : ℝ) : ℂ) := fun x => by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only [F]
    rw [inner_self_eq_norm_sq_to_K]
    simp
  let core : PreInnerProductSpace.Core ℂ W :=
    { inner := fun x y => ∫ g, F x y g ∂μ
      conj_inner_symm := fun x y => by
        show conj (∫ g, F y x g ∂μ) = ∫ g, F x y g ∂μ
        rw [← integral_conj]
        simp only [F, inner_conj_symm]
      re_inner_nonneg := fun x => by
        show 0 ≤ RCLike.re (∫ g, F x x g ∂μ)
        rw [hxx]
        simpa using integral_nonneg fun g => by positivity
      add_left := fun x y z => by
        show ∫ g, F (x + y) z g ∂μ = ∫ g, F x z g ∂μ + ∫ g, F y z g ∂μ
        rw [← integral_add (hI x z) (hI y z)]
        simp only [F, A, map_add, inner_add_left]
      smul_left := fun x y a => by
        show ∫ g, F (a • x) y g ∂μ = conj a * ∫ g, F x y g ∂μ
        rw [← integral_const_mul]
        simp only [F, A, map_smul, inner_smul_left] }
  refine ⟨{ core with definite := fun x hx => ?_ }, fun h x y => ?_⟩
  · by_contra hx0
    have hpos := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ)
      (f := fun g => ‖A g x‖ ^ 2) (x := 1) ((hA x).norm.pow 2) (HasCompactSupport.of_compactSpace _)
      (fun g => by positivity) (by simpa [A, h1] using hx0)
    have h0 : ∫ g, F x x g ∂μ = 0 := hx
    rw [hxx] at h0
    exact hpos.ne' (by exact_mod_cast h0)
  · show ∫ g, F (r h x) (r h y) g ∂μ = ∫ g, F x y g ∂μ
    rw [← integral_mul_left_eq_self (F x y) h⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp [F, A, _root_.mul_inv_rev, hm]
