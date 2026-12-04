-- Prove2me | Theorems.hex_0c.hex_e1.Thm_Formalism_IndefR_PHeisTh_sum_eV
-- name    : Formalism.IndefR.PHeisTh.sum_eV
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:49:10.913018+00:00
-- url     : https://prove2.me/theorems/0ce1ca85-d3b1-5c7e-b3cd-8ed36cc98f5e
-- title:
--   PHeis Th: sum e V
-- statement:
--   The PHeis Th construction uses the sum e V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PHeisThA.lean#L124-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PHeisThA.lean#L124-L132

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

theorem Formalism.IndefR.PHeisTh.sum_eV (V W : HSp D) (x : WA V W) : ∑ a, Co V W x a • eV V W a = x := by sorry
