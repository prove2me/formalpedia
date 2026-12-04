-- Prove2me | Theorems.hex_41.hex_1b.Thm_Formalism_FourierDecayAlt_P_CutMP_TemperedBoundGL3_sumQ_left
-- name    : Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3.sumQ_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:16:18.657551+00:00
-- url     : https://prove2.me/theorems/411b7d75-45c2-54d9-8324-f855a33c1ddf
-- title:
--   Tempered Bound GL3: sum Q left
-- statement:
--   The Tempered Bound GL3 construction uses the sum Q left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianInvariantCellAction.lean#L72-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianInvariantCellAction.lean#L72-L80

import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_9b.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvOther
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_82.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResGDifferentiableAt
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Theorems.hex_91.hex_3b.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sumQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3
noncomputable section
variable {k r : ℕ}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3.sumQ_left {ι : Type} (s : Finset ι) {t : ℕ} (κ : ι → Mx k r → ℂ)
    (a b : ι → Fin t → Fin (2 * r + k + 1)) (u : ι → ℂ) (P : Mx k r) (hκ : ∀ i ∈ s, ∀ x, κ i (P * x) = κ i x)
    (f : Mx k r → X) : sumQ s κ a b u (fun x => f (P * x)) = fun x => sumQ s κ a b u f (P * x) := by sorry
