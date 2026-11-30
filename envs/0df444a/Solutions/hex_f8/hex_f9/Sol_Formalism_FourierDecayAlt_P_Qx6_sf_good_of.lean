-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.sf_good_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:40:16.458458+00:00
-- url     : https://prove2.me/submissions/a56f53d7-884d-4dbc-9222-1f971e8a5df0

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {L : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (ho : IsOpen (UU Dc)) {T : Fn k r E → Fn k r E}
    (h1 : ∀ Φ, SmoothFam k r L (UU Dc) Φ → SmoothFam k r L (UU Dc) (T Φ))
    (h2 : ∀ Φ Ψ, SmoothFam k r L (UU Dc) Φ → SmoothFam k r L (UU Dc) Ψ →
      (∀ c ∈ OmX r, ∀ g ∈ Glev k r L, g ∈ Dc c → Φ c g = Ψ c g) →
      ∀ c ∈ OmX r, ∀ g ∈ Glev k r L, g ∈ Dc c → T Φ c g = T Ψ c g)
    (h3 : ∀ Φ Ψ, SmoothFam k r L (UU Dc) Φ → SmoothFam k r L (UU Dc) Ψ → ∀ s : ℂ,
      ∀ c ∈ OmX r, ∀ g ∈ Glev k r L, g ∈ Dc c → T (Φ + s • Ψ) c g = T Φ c g + s • T Ψ c g) :
    (sfData E L ho).Good T where
  mem := h1
  congr := fun Φ h Ψ h' he => (cutP_eq_iff _ _).2 (h2 Φ Ψ h h' ((cutP_eq_iff _ _).1 he))
  lin := fun Φ h Ψ h' s => by
    show cutP L Dc _ = cutP L Dc _ + s • cutP L Dc _
    rw [← map_smul, ← map_add]
    exact (cutP_eq_iff _ _).2 (h3 Φ Ψ h h' s)
end Formalism.FourierDecayAlt.P.Qx6
