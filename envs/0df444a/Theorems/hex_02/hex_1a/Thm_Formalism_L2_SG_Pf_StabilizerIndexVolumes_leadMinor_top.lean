-- Prove2me | Theorems.hex_02.hex_1a.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_leadMinor_top
-- name    : Formalism.L2.SG.Pf.StabilizerIndexVolumes.leadMinor_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:02:42.420444+00:00
-- url     : https://prove2.me/theorems/021a3854-5ede-5b2e-b7bf-48e31e49f86e
-- title:
--   Stabilizer Index Volumes: lead Minor top
-- statement:
--   The Stabilizer Index Volumes construction uses the lead Minor top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/GramBlockUnit.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/GramBlockUnit.lean#L12-L16

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_78.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_GramBlockUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.SG.Pf.StabilizerIndexVolumes.leadMinor_top {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    Formalism.MainNotions.S.leadMinorE Z (r + 1) = Z.det := by sorry
