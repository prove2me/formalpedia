-- Prove2me | Theorems.hex_22.hex_11.Thm_Formalism_FourierDecayAlt_P_CutMP_TemperedBoundGL3_unipotent_fixes_base_vector
-- name    : Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3.unipotent_fixes_base_vector
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:04:21.297171+00:00
-- url     : https://prove2.me/theorems/22116124-834a-57ed-8aa5-61f6d140988a
-- title:
--   Tempered Bound GL3: unipotent fixes base vector
-- statement:
--   The Tempered Bound GL3 construction uses the unipotent fixes base vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianInvariantCellAction.lean#L84-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianInvariantCellAction.lean#L84-L101

import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_9b.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvOther
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_82.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResGDifferentiableAt
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Theorems.hex_a9.hex_50.Thm_Formalism_FourierDecayAlt_P_Fr5_w1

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

theorem Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3.unipotent_fixes_base_vector (l : Fin r) (a : ℂ) {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) :
    w1 k r l a *ᵥ z = z := by sorry
