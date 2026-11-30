-- Prove2me | solution 1 for Formalism.MainNotions.InverseNormDecayBounds.decBd_add_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:00:49.849237+00:00
-- url     : https://prove2.me/submissions/12d86ba1-01b2-48bc-86b7-35c2a862fbf6

import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_65.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_DecayZeroRight_NormDec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InverseNormDecayBounds
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma₄
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.MainNotions.InverseNormDecayBounds
theorem _root_.solution {σ : Formalism.FourierDecayAlt.B.Mat k r → (H →L[ℂ] H)} {a : ℝ} {u' u1 u2 : H}
    (h1 : DecBd σ a u' u1) (h2 : DecBd σ a u' u2) : DecBd σ a u' (u1 + u2) := by
  obtain ⟨C1, h1⟩ := h1
  obtain ⟨C2, h2⟩ := h2
  refine ⟨C1 + C2, fun x hx => ?_⟩
  rw [map_add, inner_add_right, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h1 x hx) (h2 x hx))
end Formalism.MainNotions.InverseNormDecayBounds
