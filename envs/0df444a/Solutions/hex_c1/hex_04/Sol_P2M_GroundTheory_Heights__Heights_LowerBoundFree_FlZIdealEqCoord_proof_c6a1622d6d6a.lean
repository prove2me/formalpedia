-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZIdealEqCoord_proof_c6a1622d6d6a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:45:28.461692+00:00
-- url     : https://prove2.me/submissions/8eb24145-171e-43f6-8421-ee5ce67e1a94

import Mathlib
import Definitions.hex_1c.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsFlZIdealEqCoord
import Definitions.hex_7e.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFlZIdealEqCoord
import Theorems.hex_b3.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZIdealEqCoord_scaleMap_flagMinor_7c43a6d12c99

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open FlZIdealEqCoord
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace FlZIdealEqCoord
theorem _root_.solution : FlZIdealEqCoord.Statement := by
  intro Ψ _ _ N
  set y := fun p => yFl Ψ N (flZIncr Ψ N p) with hydef

  have hA : ∀ f, scaleMap Ψ N (IndefiniteRowSideFullHecke.LowerBoundFree.Nine.flZMap Ψ N f) =
      algebraMap (ConeRing Ψ N) (ConeFrac Ψ N) (mConeMap y f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp [IndefiniteRowSideFullHecke.LowerBoundFree.Nine.flZMap, mConeMap]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f p hf =>
      simp only [map_mul, hf]
      congr 1
      simp only [IndefiniteRowSideFullHecke.LowerBoundFree.Nine.flZMap, coe_eval₂Hom, eval₂_X, mConeMap, aeval_X]
      rw [scaleMap_flagMinor]
      rfl

  have hB : ∀ f, algebraMap (MvPolynomial (Ψ × Fin N × Fin N) ℚ) (ΩFl Ψ N)
      (MvPolynomial.map (Int.castRingHom ℚ) (IndefiniteRowSideFullHecke.LowerBoundFree.Nine.flZMap Ψ N f)) =
      aeval (fun _ => (1 : ΩFl Ψ N)) (mConeMap y f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp [IndefiniteRowSideFullHecke.LowerBoundFree.Nine.flZMap, mConeMap]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f p hf =>
      simp only [map_mul, hf]
      congr 1
      simp only [IndefiniteRowSideFullHecke.LowerBoundFree.Nine.flZMap, coe_eval₂Hom, eval₂_X, mConeMap, aeval_X, map_mul, aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply, mul_one]
      rw [hydef]
      dsimp only [yFl, flZIncr]
      congr 1
      rw [flagMinor, RingHom.map_det, RingHom.mapMatrix_apply]
      congr 1
      ext a b
      simp [IndefiniteRowSideFullHecke.LowerBoundFree.Nine.genT]
  ext f
  simp only [IndefiniteRowSideFullHecke.LowerBoundFree.Nine.FlZIdeal, mCoordIdeal, RingHom.mem_ker]
  constructor
  · intro hf
    have h := hA f
    rw [hf, map_zero] at h
    exact (map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h.symm
  · intro hf
    have h := hB f
    rw [hf, map_zero] at h
    have h2 := (map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h
    exact (map_eq_zero_iff _ (map_injective _ (Int.castRingHom ℚ).injective_int)).mp h2
end FlZIdealEqCoord
end GroundTheory.Heights₂.Heights.LowerBoundFree
