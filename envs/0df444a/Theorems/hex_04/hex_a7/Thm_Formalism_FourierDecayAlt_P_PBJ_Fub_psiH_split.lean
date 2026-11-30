-- Prove2me | Theorems.hex_04.hex_a7.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_psiH_split
-- name    : Formalism.FourierDecayAlt.P.PBJ.Fub.psiH_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:09:30.911148+00:00
-- url     : https://prove2.me/theorems/04a7a45a-5396-5493-9364-3625a7f3a572
-- title:
--   Fub: psi H split
-- statement:
--   The Fub construction uses the psi H split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L353-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L353-L371

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Theorems.hex_da.hex_49.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_psiH_split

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
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s))

theorem Formalism.FourierDecayAlt.P.PBJ.Fub.psiH_split (β : ℂ) (a0 : Fin 0 → Fin (p + s) → ℂ) (b0 : Fin (p + s) → Fin 0 → ℂ)
    (e1 : (Fin 0 → Fin s → ℂ) × (Fin s → Fin 0 → ℂ)) (v : U.LW (sigQ σh σb) → ℂ) (u : G.UT (p + s) → ℂ) :
    U.psiH (s := 0) β (sigQ σh σb) ((a0, b0), (v, u)) =
      U.psiH (s := s) β σh ((Matrix.of.symm (aN σh σb v), Matrix.of.symm (bN p s u)), (v1 σh σb v, u1 p s u)) *
        U.psiH (s := 0) β σb (e1, (v2 σh σb v, u2 p s u)) := by sorry
