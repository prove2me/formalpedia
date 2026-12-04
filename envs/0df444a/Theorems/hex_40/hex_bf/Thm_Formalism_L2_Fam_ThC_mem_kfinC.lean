-- Prove2me | Theorems.hex_40.hex_bf.Thm_Formalism_L2_Fam_ThC_mem_kfinC
-- name    : Formalism.L2.Fam.ThC.mem_kfinC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:55:33.834545+00:00
-- url     : https://prove2.me/theorems/40bf7227-d5b6-599c-bb52-04a1bb462d1b
-- title:
--   Th C: mem kfin C
-- statement:
--   The Th C construction uses the mem kfin C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCW.lean#L313-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCW.lean#L313-L330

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

theorem Formalism.L2.Fam.ThC.mem_kfinC (h0 : FockCxEx D) (hA : PolAdd ψ) {V W : HSp D} (a : V.rank ≠ W.rank) (b : V.SigOK) (c : W.SigOK)
    (Φ : schC ψ V W) : Φ ∈ kfinC ψ V W ↔ IsPolFock ψ (th0 D) V W (cptC V) (cptC W) Φ.1 := by sorry
