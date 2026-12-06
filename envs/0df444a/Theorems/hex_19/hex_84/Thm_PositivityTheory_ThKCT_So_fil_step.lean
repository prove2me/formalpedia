-- Prove2me | Theorems.hex_19.hex_84.Thm_PositivityTheory_ThKCT_So_fil_step
-- name    : PositivityTheory.ThKCT.So.fil_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:05:15.53817+00:00
-- url     : https://prove2.me/theorems/19846590-62e6-59ab-871e-276a28f03251
-- title:
--   So: fil step
-- statement:
--   The So construction uses the fil step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KFinAn.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KFinAn.lean#L27-L31

import Mathlib
import Definitions.hex_74.hex_85.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_PolynomialFunctionalEvalContinuous
import Definitions.hex_96.hex_b3.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinAn
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.So
open PositivityTheory.ThKOwn.KPol
open scoped SchwartzMap LineDeriv
variable {S ι : Type} [AddCommGroup S] [Module ℂ S]

theorem PositivityTheory.ThKCT.So.fil_step (P : Submodule ℂ S) (D : ι → S →ₗ[ℂ] S) {m : ℕ} {f g : S} (hf : f ∈ fil P D m)
    (hg : g ∈ Submodule.span ℂ (Set.range fun i => D i f)) : g ∈ fil P D (m + 1) := by sorry
