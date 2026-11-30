-- Prove2me | Theorems.hex_34.hex_1f.Thm_Formalism_IndefR_PeterssonHilbertSpace_countable_GQ
-- name    : Formalism.IndefR.PeterssonHilbertSpace.countable_GQ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:05:59.307696+00:00
-- url     : https://prove2.me/theorems/341f7888-f9a3-5b67-a3f3-f4fd8d7f450f
-- title:
--   Petersson Hilbert Space: countable GQ
-- statement:
--   The Petersson Hilbert Space construction uses the countable GQ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MeasurableMulGA.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MeasurableMulGA.lean#L15-L16

import Definitions.hex_38.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_PeterssonHilbertSpace
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_7c.hex_f3.Def_Formalism_LocalToGlobal_IndefiniteReal_MeasurableMulGA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory
open Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.PeterssonHilbertSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.PeterssonHilbertSpace.countable_GQ (V : HSp D) : Countable (GQ V) := by sorry
