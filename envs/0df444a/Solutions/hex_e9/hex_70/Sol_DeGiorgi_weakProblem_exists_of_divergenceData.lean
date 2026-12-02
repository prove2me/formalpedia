-- Prove2me | solution 1 for DeGiorgi.weakProblem_exists_of_divergenceData
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:10:43.034163+00:00
-- url     : https://prove2.me/submissions/076b8311-2227-479f-b1dd-24df8af5b68e

import Definitions.hex_67.hex_64.Def_DeGiorgi_WeakFormulation_CoefficientOperator
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Extend
import Definitions.hex_03.hex_a7.Def_DeGiorgi_WeakFormulation_ExistenceTheory
import Theorems.hex_05.hex_f2.Thm_DeGiorgi_weakProblem_exists
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_ee.hex_17.Thm_DeGiorgi_divergenceRHSOfField_add
import Theorems.hex_f2.hex_d4.Thm_DeGiorgi_divergenceRHSOfField_smul
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_bc.hex_40.Thm_DeGiorgi_weakProblemRHSOfField_bound
import Theorems.hex_94.hex_41.Thm_DeGiorgi_weakProblemRHSOfField_eq_of_memH01
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E}
    (hd : 2 ≤ d)
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (A : EllipticCoeff d Ω)
    {F : E → E} (hF : MemLp F 2 (volume.restrict Ω)) :
    ∃ u : E → ℝ,
      IsWeakSolution (d := d)
        ⟨Ω, hΩ, hΩ_bdd, A, weakProblemRHSOfField (Ω := Ω) F⟩ u := by
  refine weakProblem_exists hd hΩ hΩ_bdd A (weakProblemRHSOfField (Ω := Ω) F) ?_ ?_ ?_
  · intro u v hu0 hv0
    let hu : MemW1pWitness 2 u Ω :=
      DeGiorgi.MemW1p.someWitness (MemW01p.memW1p hu0)
    let hv : MemW1pWitness 2 v Ω :=
      DeGiorgi.MemW1p.someWitness (MemW01p.memW1p hv0)
    have huv0 : MemH01 (fun x => u x + v x) Ω := MemW01p.add hu0 hv0
    let huv : MemW1pWitness 2 (fun x => u x + v x) Ω := hu.add hv
    calc
      weakProblemRHSOfField (Ω := Ω) F (fun x => u x + v x)
          = divergenceRHSOfField F huv := by
              exact weakProblemRHSOfField_eq_of_memH01 hΩ huv0 huv
      _ = divergenceRHSOfField F hu + divergenceRHSOfField F hv := by
            exact divergenceRHSOfField_add hF hu hv
      _ = weakProblemRHSOfField (Ω := Ω) F u + weakProblemRHSOfField (Ω := Ω) F v := by
            rw [weakProblemRHSOfField_eq_of_memH01 hΩ hu0 hu,
              weakProblemRHSOfField_eq_of_memH01 hΩ hv0 hv]
  · intro c u hu0
    let hu : MemW1pWitness 2 u Ω :=
      DeGiorgi.MemW1p.someWitness (MemW01p.memW1p hu0)
    have hcu0 : MemH01 (fun x => c * u x) Ω := by
      simpa [Pi.smul_apply, smul_eq_mul] using (MemW01p.smul c hu0)
    let hcu : MemW1pWitness 2 (fun x => c * u x) Ω := hu.smul c
    calc
      weakProblemRHSOfField (Ω := Ω) F (fun x => c * u x)
          = divergenceRHSOfField F hcu := by
              exact weakProblemRHSOfField_eq_of_memH01 hΩ hcu0 hcu
      _ = c * divergenceRHSOfField F hu := by
            exact divergenceRHSOfField_smul c hu
      _ = c * weakProblemRHSOfField (Ω := Ω) F u := by
            rw [weakProblemRHSOfField_eq_of_memH01 hΩ hu0 hu]
  · refine ⟨(∫ x, ‖F x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)), by positivity, ?_⟩
    intro v hv0 hv
    exact weakProblemRHSOfField_bound hΩ hF v hv0 hv
end DeGiorgi
