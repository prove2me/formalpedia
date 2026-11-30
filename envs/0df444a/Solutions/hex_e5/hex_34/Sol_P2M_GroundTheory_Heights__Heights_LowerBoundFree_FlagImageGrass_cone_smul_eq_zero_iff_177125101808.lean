-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_cone_smul_eq_zero_iff_177125101808
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:19:17.228167+00:00
-- url     : https://prove2.me/submissions/93feeb99-b099-4f40-9544-8acb07e318ba

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_97.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagImageGrass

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 Matrix
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
variable {K : Type} {ι : K → Type}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
theorem _root_.solution {Ω : Type} [Field Ω] (c : K → Ω) (hc : ∀ k, c k ≠ 0)
    (y : (Σ k, ι k) → Ω) (F : MvPolynomial (Σ k, ι k) ℤ) :
    eval₂ (Int.castRingHom _) (fun p => C (c p.1 * y p) * X p.1 : (Σ k, ι k) → MvPolynomial K Ω) F = 0 ↔
      eval₂ (Int.castRingHom _) (fun p => C (y p) * X p.1 : (Σ k, ι k) → MvPolynomial K Ω) F = 0 := by
  let D : (K → Ω) → MvPolynomial K Ω →ₐ[Ω] MvPolynomial K Ω := fun c => aeval fun k => C (c k) * X k
  have hD : eval₂ (Int.castRingHom _) (fun p => C (c p.1 * y p) * X p.1 : (Σ k, ι k) → MvPolynomial K Ω) F =
      D c (eval₂ (Int.castRingHom _) (fun p => C (y p) * X p.1 : (Σ k, ι k) → MvPolynomial K Ω) F) := by
    induction F using MvPolynomial.induction_on with
    | C a => simp only [eval₂_C, Int.coe_castRingHom, map_intCast]
    | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
    | mul_X p q hp =>
      rw [eval₂_mul, eval₂_mul, map_mul, hp]
      simp only [eval₂_X, aeval_X, D, map_mul, aeval_C, algebraMap_eq, C_mul]
      ring
  have hinv : ∀ G, D (fun k => (c k)⁻¹) (D c G) = G := by
    intro G
    have : (D fun k => (c k)⁻¹).comp (D c) = AlgHom.id Ω _ := by
      apply MvPolynomial.algHom_ext
      intro k
      simp only [D, AlgHom.comp_apply, aeval_X, map_mul, aeval_C, algebraMap_eq, AlgHom.id_apply]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (hc k), C_1, one_mul]
    exact congrArg (fun φ => φ G) this
  rw [hD]
  exact ⟨fun h => by rw [← hinv (eval₂ _ _ F), h, map_zero], fun h => by rw [h, map_zero]⟩
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
