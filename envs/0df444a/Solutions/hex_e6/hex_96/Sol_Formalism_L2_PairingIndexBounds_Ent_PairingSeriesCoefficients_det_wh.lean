-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.PairingSeriesCoefficients.det_wh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:48:23.290012+00:00
-- url     : https://prove2.me/submissions/8dab67e8-1472-46b5-9522-b99b35775d66

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
import Definitions.hex_28.hex_8f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_TransposedFrameImageBlockwiseHolds
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.PairingSeriesCoefficients
namespace Formalism.L2.PairingIndexBounds.Ent.PairingSeriesCoefficients
theorem _root_.solution {σ R : Type} [CommRing R] (w : σ → ℕ) {m : ℕ} (M : Matrix (Fin m) (Fin m) (MvPolynomial σ R)) (d : ℕ)
    (h : ∀ i i', IsWeightedHomogeneous w (M i i') d) : IsWeightedHomogeneous w M.det (m * d) := by
  rw [Matrix.det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun τ _ => ?_
  have h1 : IsWeightedHomogeneous w (∏ i, M (τ i) i) (m * d) := by
    have := IsWeightedHomogeneous.prod (w := w) Finset.univ (fun i => M (τ i) i) (fun _ => d) fun i _ => h (τ i) i
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h2 | h2
  · rw [h2, one_smul]
    exact h1
  · rw [h2, Units.neg_smul, one_smul]
    exact (mem_weightedHomogeneousSubmodule R w _ _).1
      (neg_mem ((mem_weightedHomogeneousSubmodule R w _ _).2 h1))
end Formalism.L2.PairingIndexBounds.Ent.PairingSeriesCoefficients
