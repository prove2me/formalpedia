-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.off_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:40:17.832048+00:00
-- url     : https://prove2.me/submissions/976e788d-4ad6-4719-8033-9e1b1da2c010

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par}
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution {δ δ' : ℕ → ℤ} {ρ τ σ : M.Ty P} (h : Off δ ρ τ) (h' : Off δ' τ σ) : Off (δ + δ') ρ σ := by
  intro i; rw [h' i, h i]; simp only [Pi.add_apply]; ring
end Formalism.FourierDecayAlt.P.NFx4.SX
