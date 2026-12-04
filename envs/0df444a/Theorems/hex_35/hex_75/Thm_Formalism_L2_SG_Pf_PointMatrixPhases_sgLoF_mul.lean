-- Prove2me | Theorems.hex_35.hex_75.Thm_Formalism_L2_SG_Pf_PointMatrixPhases_sgLoF_mul
-- name    : Formalism.L2.SG.Pf.PointMatrixPhases.sgLoF_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:45:02.091154+00:00
-- url     : https://prove2.me/theorems/3575aa97-4ad9-52b2-92a9-f48a39ccd801
-- title:
--   Point Matrix Phases: sg Lo F mul
-- statement:
--   The Point Matrix Phases construction uses the sg Lo F mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PointMatrixPhases.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PointMatrixPhases.lean#L34-L41

import Mathlib
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_4b.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PointMatrixPhases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PointMatrixPhases
open Formalism.MainNotions.S Formalism.L2.SG.Pf
variable {K : Type} [Field K] {N : ℕ}

theorem Formalism.L2.SG.Pf.PointMatrixPhases.sgLoF_mul {A B : Matrix (Fin N) (Fin N) K} (hA : IsLoUni A) (hB : IsLoUni B) :
    sgLoF (A * B) = sgLoF A + sgLoF B := by sorry
