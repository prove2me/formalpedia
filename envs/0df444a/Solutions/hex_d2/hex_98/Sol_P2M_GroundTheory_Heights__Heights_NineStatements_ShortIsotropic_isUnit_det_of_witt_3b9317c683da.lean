-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_isUnit_det_of_witt_3b9317c683da
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:55:35.303828+00:00
-- url     : https://prove2.me/submissions/8cc4745b-b1c6-4acd-9327-ea95f17e78b7

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic
import Theorems.hex_1f.hex_39.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_det_signMat_ne_zero_1b3fa7400ea7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
open GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
namespace GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
theorem _root_.solution {M P : Matrix (Fin N) (Fin N) ℂ} (hW : Pᴴ * M * P = signMat N j) : IsUnit P.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  have h := congrArg Matrix.det hW
  rw [Matrix.det_mul, h0, mul_zero] at h
  exact det_signMat_ne_zero N j h.symm
end GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
