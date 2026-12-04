-- Prove2me | Theorems.hex_37.hex_a8.Thm_Formalism_L2_Fam_ThC_embRel_mul
-- name    : Formalism.L2.Fam.ThC.embRel_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:14:59.987153+00:00
-- url     : https://prove2.me/theorems/37a88969-54fe-5de7-9670-5bfaa12f35d7
-- title:
--   Th C: emb Rel mul
-- statement:
--   The Th C construction uses the emb Rel mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCP.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCP.lean#L104-L108

import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Definitions.hex_7e.hex_71.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCP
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
open Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂
variable {D : D7}

theorem Formalism.L2.Fam.ThC.embRel_mul {A B : HSp D} {ι : B.V →ₗ[D.host.E] A.V} {g g' : GA D A} {h h' : GA D B} (a : EmbRel A B ι g h)
    (b : EmbRel A B ι g' h') : EmbRel A B ι (g * g') (h * h') := by sorry
