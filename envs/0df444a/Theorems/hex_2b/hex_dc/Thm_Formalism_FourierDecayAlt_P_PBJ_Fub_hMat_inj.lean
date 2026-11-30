-- Prove2me | Theorems.hex_2b.hex_dc.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_hMat_inj
-- name    : Formalism.FourierDecayAlt.P.PBJ.Fub.hMat_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:09:40.816133+00:00
-- url     : https://prove2.me/theorems/2bdcdee4-9de4-5fad-8035-0268697e31e9
-- title:
--   Fub: h Mat inj
-- statement:
--   The Fub construction uses the h Mat inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L694-L711
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L694-L711

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Fub
variable {p s : ℕ}

theorem Formalism.FourierDecayAlt.P.PBJ.Fub.hMat_inj {m : ℕ} (σ σ' : Equiv.Perm (Fin m)) (d d' : Fin m → ℂ) (hd' : ∀ i, d' i ≠ 0)
    (h : U.hMat σ d = U.hMat σ' d') : σ = σ' ∧ d = d' := by sorry
