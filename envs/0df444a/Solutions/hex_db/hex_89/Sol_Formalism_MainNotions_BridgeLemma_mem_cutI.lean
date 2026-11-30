-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.mem_cutI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:23:09.99514+00:00
-- url     : https://prove2.me/submissions/aa5e2ed2-5ac8-48e7-a476-646fc46bd9e7

import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_b5.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaBoundOnBoundary
import Definitions.hex_24.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VandermondeRatioHarmonic
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Theorems.hex_83.hex_aa.Thm_Formalism_MainNotions_BridgeLemma_cfg_v


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) (l : ℕ) (h1 : 1 ≤ l) (h2 : l ≤ D.R.k - 2) (d : ℝ) (hd1 : 5 / 2 ≤ d)
    (hd2 : d ≤ (D.s.Del : ℝ) / 2) :
    (cfgOf D τ).v l + (d - vOne D τ l) = d ∧ (d - vOne D τ l) ∈ (cfgOf D τ).cutI l := by
  have hv := cfg_v D τ l h1 (by omega)
  have hD : (cfgOf D τ).Del = (D.s.Del : ℝ) := rfl
  refine ⟨by rw [hv]; ring, ?_⟩
  show 5 / 2 ≤ (cfgOf D τ).v l + (d - vOne D τ l) ∧ (cfgOf D τ).v l + (d - vOne D τ l) ≤ (cfgOf D τ).Del / 2
  rw [hv, hD]
  constructor <;> linarith
end Formalism.MainNotions.BridgeLemma
