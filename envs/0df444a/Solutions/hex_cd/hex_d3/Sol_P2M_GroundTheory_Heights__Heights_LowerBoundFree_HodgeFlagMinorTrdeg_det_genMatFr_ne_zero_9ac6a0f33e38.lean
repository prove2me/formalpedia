-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_det_genMatFr_ne_zero_9ac6a0f33e38
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:38:30.476023+00:00
-- url     : https://prove2.me/submissions/1b682647-7a07-4fb1-a726-4160002b563b

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagMinorTrdeg
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Definitions.hex_dc.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagMinorTrdeg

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
open GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
variable (F : Type) [Field F] (Ψ : Type)
variable {n j : ℕ} (h : j ≤ n)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
theorem _root_.solution (m : ℕ) (τ : Ψ) : (genMatFr F Ψ m τ).det ≠ 0 := by
  let f : MvPolynomial (Fin m × Fin m) F →+* GenFrac F Ψ m :=
    (algebraMap (MvPolynomial (Ψ × Fin m × Fin m) F) (GenFrac F Ψ m)).comp (rename fun q => (τ, q)).toRingHom
  have hf : Function.Injective f := (IsFractionRing.injective _ _).comp (rename_injective _ (Prod.mk_right_injective τ))
  have e : genMatFr F Ψ m τ = f.mapMatrix (Matrix.mvPolynomialX (Fin m) (Fin m) F) := by
    ext a b
    simp [f, genMatFr, Matrix.mvPolynomialX]
  rw [e, ← RingHom.map_det]
  intro h0
  exact Matrix.det_mvPolynomialX_ne_zero (Fin m) F (hf (h0.trans (map_zero f).symm))
end GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
