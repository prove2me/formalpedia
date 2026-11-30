-- Prove2me | Theorems.hex_31.hex_b8.Thm_Formalism_L2_SG_GramJoint_gtermJoint_of
-- name    : Formalism.L2.SG.GramJoint.gtermJoint_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:31:45.373954+00:00
-- url     : https://prove2.me/theorems/31b88d5e-7441-5d8c-a9fa-b5501f615e35
-- title:
--   Gram Joint: gterm Joint of
-- statement:
--   The Gram Joint construction uses the gterm Joint of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/GramJoint.lean#L279-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/GramJoint.lean#L279-L291

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.GramJoint
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Lat

theorem Formalism.L2.SG.GramJoint.gtermJoint_of (h : GNonnegAt) (D : D7) : GtermJoint D := by sorry
