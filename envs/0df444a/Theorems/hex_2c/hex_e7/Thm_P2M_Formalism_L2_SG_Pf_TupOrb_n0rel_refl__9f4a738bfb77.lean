-- Prove2me | Theorems.hex_2c.hex_e7.Thm_P2M_Formalism_L2_SG_Pf_TupOrb_n0rel_refl__9f4a738bfb77
-- name    : P2M_Formalism_L2_SG_Pf_TupOrb_n0rel_refl__9f4a738bfb77
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:54:46.228589+00:00
-- url     : https://prove2.me/theorems/2ce7a4dc-3e1b-5dac-8504-906da7532210
-- title:
--   P2 M Formalism L2 SG Pf Tup Orb n0rel refl  9f4a738bfb77: P2 M Formalism L2 SG Pf Tup Orb n0rel refl  9f4a738bfb77
-- statement:
--   The P2 M Formalism L2 SG Pf Tup Orb n0rel refl  9f4a738bfb77 construction uses the P2 M Formalism L2 SG Pf Tup Orb n0rel refl  9f4a738bfb77 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOrb.lean#L269-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOrb.lean#L269-L271

import Mathlib
import Definitions.hex_71.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RepAtTup
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_04.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOrb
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupOrb
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_L2_SG_Pf_TupOrb_n0rel_refl__9f4a738bfb77 {T T' : D.host.E} {F0 : FlagG (VS D) D.R.rS T} (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (F' : LFlag (VS D) D.R.rS T') : CntLocal.NilradicalFlagMoved F0 Λ F' F' := by sorry

alias «Formalism».«L2».«SG».«Pf».«TupOrb».«n0rel_refl'» := P2M_Formalism_L2_SG_Pf_TupOrb_n0rel_refl__9f4a738bfb77
