-- Prove2me | Theorems.hex_2c.hex_7c.Thm_Formalism_L2_PairingIndexBounds_Rec_modelXiNZ_of
-- name    : Formalism.L2.PairingIndexBounds.Rec.modelXiNZ_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:29:25.147878+00:00
-- url     : https://prove2.me/theorems/2c7cb8dd-b14f-585d-a953-ac80af670349
-- title:
--   Rec: model Xi NZ of
-- statement:
--   The Rec construction uses the model Xi NZ of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/RecursiveLatticeMembership/ModelXiNZOf.lean#L29-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/RecursiveLatticeMembership/ModelXiNZOf.lean#L29-L68

import Definitions.hex_e1.hex_fe.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_Bridge
import Definitions.hex_8e.hex_9a.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_MovesComposeU
import Definitions.hex_98.hex_25.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_ModelXiNZOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Mv Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity

theorem Formalism.L2.PairingIndexBounds.Rec.modelXiNZ_of (hH : HalvesRec) (D : D7) : ModelXiNZ D := by sorry
