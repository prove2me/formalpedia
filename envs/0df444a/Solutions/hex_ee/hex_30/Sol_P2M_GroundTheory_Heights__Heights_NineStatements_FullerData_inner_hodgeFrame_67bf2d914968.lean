-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_inner_hodgeFrame_67bf2d914968
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T21:32:51.712294+00:00
-- url     : https://prove2.me/submissions/97c79db5-6ded-4283-81c7-ab713285b418

import Mathlib
import Definitions.hex_e0.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsFurther
import Definitions.hex_a7.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PowLeSqrtDetGram
import Definitions.hex_85.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_LinearIndependentReal
import Definitions.hex_7c.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PFirstMinPos
import Definitions.hex_91.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_HodgeFrameInjective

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
open GroundTheory.Heights₂.Heights.NineStatements.FullerData
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
  (D : FullerData II Ψ K ι Ω E Em)
namespace GroundTheory.Heights₂.Heights.NineStatements.FullerData
theorem _root_.solution (z : (Σ k, ι k) → ℂ) (v w : Fin D.N → Em) :
    inner ℝ (D.hodgeFrame z (D.embHom v)) (D.hodgeFrame z (D.embHom w)) = D.hodgeInner z v w := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, hodgeInner]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [hodgeFrame, embHom, LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, WithLp.ofLp_toLp, Complex.inner, map_mul, Complex.conj_ofReal]
  have hs : Real.sqrt (2 * ‖D.herm.emb τ D.herm.ξ‖) * Real.sqrt (2 * ‖D.herm.emb τ D.herm.ξ‖) =
      2 * ‖D.herm.emb τ D.herm.ξ‖ := Real.mul_self_sqrt (by positivity)
  rw [show ∀ (s : ℝ) (u x : ℂ), (s * x * ((s : ℂ) * starRingEnd ℂ u)).re = (s * s) * (starRingEnd ℂ u * x).re by
    intro s u x
    rw [show (s : ℂ) * x * ((s : ℂ) * starRingEnd ℂ u) = ((s * s : ℝ) : ℂ) * (starRingEnd ℂ u * x) by
      push_cast
      ring, Complex.re_ofReal_mul], hs]
end GroundTheory.Heights₂.Heights.NineStatements.FullerData
