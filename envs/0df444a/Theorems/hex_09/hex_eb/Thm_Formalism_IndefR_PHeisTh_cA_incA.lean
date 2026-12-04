-- Prove2me | Theorems.hex_09.hex_eb.Thm_Formalism_IndefR_PHeisTh_cA_incA
-- name    : Formalism.IndefR.PHeisTh.cA_incA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:48:59.873083+00:00
-- url     : https://prove2.me/theorems/09ebe2ed-3bb6-554d-9f9a-0890f2421d02
-- title:
--   PHeis Th: c A inc A
-- statement:
--   The PHeis Th construction uses the c A inc A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PHeisThA.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PHeisThA.lean#L72-L76

import Definitions.hex_c3.hex_0f.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisThP
import Definitions.hex_6d.hex_17.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisThA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis
  IsDedekindDomain NumberField Formalism.IndefR.PHeisFC
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.PHeisTh
variable {D : D7}

theorem Formalism.IndefR.PHeisTh.cA_incA (e : D.host.E) : cA D (incA D e) = incA D (D.sp.cm.sig e) := by sorry
