-- Prove2me | Theorems.hex_17.hex_47.Thm_Formalism_L2_SG_Pf_RelPtR_relPtExPR_holds
-- name    : Formalism.L2.SG.Pf.RelPtR.relPtExPR_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:41:52.9656+00:00
-- url     : https://prove2.me/theorems/1747f3bd-d3af-55b6-9139-235ce7422295
-- title:
--   Rel Pt R: rel Pt Ex PR holds
-- statement:
--   The Rel Pt R construction uses the rel Pt Ex PR holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/RelPtR.lean#L110-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/RelPtR.lean#L110-L118

import Mathlib
import Definitions.hex_28.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BDataOfR
import Definitions.hex_95.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RelPtR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelPtR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ)
variable (u u' : D.what₂.Word)

theorem Formalism.L2.SG.Pf.RelPtR.relPtExPR_holds : Formalism.L2.SG.Pf.BDatR.RelPtExPR u u' C := by sorry
