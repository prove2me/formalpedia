-- Prove2me | Theorems.hex_1c.hex_0d.Thm_Formalism_MainNotions_flipOneThree_Inst_instance_ring_standard
-- name    : Formalism.MainNotions.flipOneThree.Inst.instance_ring_standard
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T09:22:20.062125+00:00
-- url     : https://prove2.me/theorems/1c0dba67-1f5a-5067-813e-5c66765c3b6a
-- title:
--   Inst: instance ring standard
-- statement:
--   The Inst construction uses the instance ring standard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FlipOneThree.lean#L105-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FlipOneThree.lean#L105-L105

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_42.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_ObjBridge
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_44.hex_ff.Def_Formalism_MahlerMeasure_WithMargin
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree
open MvPolynomial Finset Formalism.MainNotions.G
attribute [instance] Inst.ringW Inst.domW Inst.dvrW Inst.fieldQ Inst.algW Inst.ring Inst.dom Inst.dvr Inst.fieldK
  Inst.algO

theorem Formalism.MainNotions.flipOneThree.Inst.instance_ring_standard (X : Inst) : AdmissibleDVR X.L.p X.L.n' X.O := by sorry
