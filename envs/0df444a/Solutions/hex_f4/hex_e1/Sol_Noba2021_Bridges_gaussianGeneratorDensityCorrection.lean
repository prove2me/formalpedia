-- Prove2me | solution 1 for Noba2021.Bridges.gaussianGeneratorDensityCorrection
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:38:45.776347+00:00
-- url     : https://prove2.me/submissions/f02a0134-b276-41c9-bcef-96fb84c41024

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_7e.hex_34.Thm_Noba2021_generator_continuous
import Theorems.hex_22.hex_cc.Thm_Noba2021_Bridges_localDensityCorrection
import Mathlib
open MeasureTheory Set ProbabilityTheory Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Base M) (hσ : 0 < M.σ2) (w d e : ℝ → ℝ) (q a : ℝ)
    (hC : Cline2 w d e) (hE : ∀ x ≥ a, e x = 0)
    (hAE : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) a), generator M w d e x-q*w x=0) :
    ∃ E : ℝ → ℝ, Cline2 w d E ∧ (∀ x ≥ a, E x = 0) ∧
      ∀ x ∈ Ioo (0:ℝ) a, generator M w d E x-q*w x=0 := by
  classical
  have hσ' : (0:ℝ) < M.σ2 := by exact_mod_cast hσ
  have hnbv : ¬ BV M := fun h => hσ.ne' h.1
  let J (x : ℝ) := ∫ z, jumpIntegrand w d x z ∂M.ν
  have hJ : ContinuousOn J (Ioi 0) := (Noba2021.generator_continuous P F M hM w d e
    hC.1 (fun _ => hC)).2 hnbv
  let c (x : ℝ) := (q*w x-M.γ*d x-J x)/((M.σ2:ℝ)/2)
  have hc : ContinuousOn c (Ioi 0) := ((hC.1.1.continuousOn.const_mul q).sub
    (hC.2.1.const_mul M.γ)).sub hJ |>.div_const _
  have hσ0 : (M.σ2:ℝ)/2 ≠ 0 := (by positivity : 0 < (M.σ2:ℝ)/2).ne'
  have heq : c =ᵐ[volume.restrict (Ioo (0:ℝ) a)] e := by
    filter_upwards [hAE] with x hx
    unfold c
    apply (div_eq_iff hσ0).mpr
    change M.γ*d x+(M.σ2:ℝ)/2*e x+J x-q*w x=0 at hx
    linarith
  let E := (Ioo (0:ℝ) a).piecewise c e
  have hD := Noba2021.Bridges.localDensityCorrection d e c a hC.2.2.2 hc heq
  refine ⟨E,⟨hC.1,hC.2.1,hC.2.2.1,hD⟩,?_,?_⟩
  · intro x hx
    have H : x ∉ Ioo (0:ℝ) a := fun h => h.2.not_ge hx
    simp [E,H,hE x hx]
  · intro x hx
    change M.γ*d x+(M.σ2:ℝ)/2*E x+J x-q*w x=0
    rw [show E x = c x by simp [E,hx]]
    unfold c
    field_simp [hσ0] <;> ring
