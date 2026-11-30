-- Prove2me | Theorems.hex_3e.hex_0e.Thm_Formalism_FourierDecayAlt_P_PBM_eI_eB
-- name    : Formalism.FourierDecayAlt.P.PBM.eI_eB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:50:04.042722+00:00
-- url     : https://prove2.me/theorems/3e0e18b4-fca6-5477-b563-4e1751121a2a
-- title:
--   PBM: e I e B
-- statement:
--   The PBM construction uses the e I e B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean#L280-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean#L280-L282

import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k j : ℕ}
attribute [local instance] uniqueFinZeroSucc

theorem Formalism.FourierDecayAlt.P.PBM.eI_eB (a : Fin j) : eI k (j + 0) ⟨a.val, by omega⟩ = eB k j 0 (Sum.inl (Sum.inl a)) := by sorry
