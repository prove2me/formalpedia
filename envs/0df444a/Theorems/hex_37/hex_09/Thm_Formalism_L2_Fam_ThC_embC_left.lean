-- Prove2me | Theorems.hex_37.hex_09.Thm_Formalism_L2_Fam_ThC_embC_left
-- name    : Formalism.L2.Fam.ThC.embC_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:26:54.193149+00:00
-- url     : https://prove2.me/theorems/3709a6bb-a95e-59be-aa45-168bde1e747e
-- title:
--   Th C: emb C left
-- statement:
--   The Th C construction uses the emb C left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCP.lean#L118-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCP.lean#L118-L121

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

theorem Formalism.L2.Fam.ThC.embC_left (hU : EmbU D) (hR : EmbRat D) {A B : HSp D} {ι : B.V →ₗ[D.host.E] A.V} (h : EmbCond A B ι)
    {γ : GA D B} (hγ : γ ∈ GQ B) : ∃ γ' ∈ GQ A, EmbRel A B ι γ' γ ∧ ∀ x, embC h (γ * x) = γ' * embC h x := by sorry
