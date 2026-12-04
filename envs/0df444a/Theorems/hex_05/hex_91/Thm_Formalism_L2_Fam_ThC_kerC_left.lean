-- Prove2me | Theorems.hex_05.hex_91.Thm_Formalism_L2_Fam_ThC_kerC_left
-- name    : Formalism.L2.Fam.ThC.kerC_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:01:27.774374+00:00
-- url     : https://prove2.me/theorems/059140a6-2240-5621-8f5a-55c3a76ef73b
-- title:
--   Th C: ker C left
-- statement:
--   The Th C construction uses the ker C left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCW.lean#L235-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCW.lean#L235-L240

import Definitions.hex_3b.hex_9a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCOB
import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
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
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ}

theorem Formalism.L2.Fam.ThC.kerC_left {V W : HSp D} {χ χ' : chrA D} {Om : GA D V × GA D W →* Module.End ℂ (schC ψ V W)}
    (h : IsWeil ψ V W χ χ' Om) (Φ : schC ψ V W) {γ : GA D V} (hγ : γ ∈ GQ V) (g : GA D V) (x : GA D W) :
    kerC Om Φ (γ * g) x = kerC Om Φ g x := by sorry
