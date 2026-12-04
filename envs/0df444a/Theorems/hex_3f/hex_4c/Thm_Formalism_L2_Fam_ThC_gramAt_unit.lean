-- Prove2me | Theorems.hex_3f.hex_4c.Thm_Formalism_L2_Fam_ThC_gramAt_unit
-- name    : Formalism.L2.Fam.ThC.gramAt_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:22:26.256725+00:00
-- url     : https://prove2.me/theorems/3f4c177c-cdf9-50f5-a5ac-2114dcbe6bdb
-- title:
--   Th C: gram At unit
-- statement:
--   The Th C construction uses the gram At unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCS.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCS.lean#L51-L54

import Definitions.hex_b0.hex_65.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCI
import Definitions.hex_3d.hex_7b.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : InfF D) (V : HSp D)
variable {θ V}

theorem Formalism.L2.Fam.ThC.gramAt_unit (V : HSp D) (τ : D.what₂.Tau) : IsUnit (gramAt D V τ).det := by sorry
