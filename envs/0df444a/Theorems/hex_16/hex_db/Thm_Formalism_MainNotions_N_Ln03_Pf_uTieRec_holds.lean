-- Prove2me | Theorems.hex_16.hex_db.Thm_Formalism_MainNotions_N_Ln03_Pf_uTieRec_holds
-- name    : Formalism.MainNotions.N.Ln03.Pf.uTieRec_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:26:32.413331+00:00
-- url     : https://prove2.me/theorems/16db571a-ccf0-5b0d-8416-539b63bcfb54
-- title:
--   Pf: u Tie Rec holds
-- statement:
--   The Pf construction uses the u Tie Rec holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfUTieRec.lean#L64-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfUTieRec.lean#L64-L96

import Definitions.hex_7f.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_TeichOnto
import Definitions.hex_ad.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfUTieRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Module IsLocalRing Formalism.MainNotions.N.Ln03

theorem Formalism.MainNotions.N.Ln03.Pf.uTieRec_holds (D : D7) (HW : HWOf D.loc) : UTieRec D HW := by sorry
