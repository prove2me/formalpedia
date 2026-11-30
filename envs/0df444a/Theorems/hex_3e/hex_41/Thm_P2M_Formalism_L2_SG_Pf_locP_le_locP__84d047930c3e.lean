-- Prove2me | Theorems.hex_3e.hex_41.Thm_P2M_Formalism_L2_SG_Pf_locP_le_locP__84d047930c3e
-- name    : P2M_Formalism_L2_SG_Pf_locP_le_locP__84d047930c3e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:57:12.6269+00:00
-- url     : https://prove2.me/theorems/3e41323d-11f1-4b8c-aec2-509dd05e587d
-- title:
--   P2 M Formalism L2 SG Pf loc P le loc P  84d047930c3e: P2 M Formalism L2 SG Pf loc P le loc P  84d047930c3e
-- statement:
--   The P2 M Formalism L2 SG Pf loc P le loc P  84d047930c3e construction uses the P2 M Formalism L2 SG Pf loc P le loc P  84d047930c3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L560-L564
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L560-L564

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem P2M_Formalism_L2_SG_Pf_locP_le_locP__84d047930c3e {P : Ideal (𝓞 E)} [P.IsPrime] {M N : Submodule (𝓞 E) S.V} (h : M ≤ Formalism.HermitianLatticesTheory.localization₂ P N) :
    Formalism.HermitianLatticesTheory.localization₂ P M ≤ Formalism.HermitianLatticesTheory.localization₂ P N := by sorry

alias «Formalism».«L2».«SG».«Pf».«locP_le_locP'» := P2M_Formalism_L2_SG_Pf_locP_le_locP__84d047930c3e
