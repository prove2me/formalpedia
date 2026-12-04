-- Prove2me | Theorems.hex_42.hex_ab.Thm_Formalism_L2_Fam_ThC_towC_sig
-- name    : Formalism.L2.Fam.ThC.towC_sig
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:14:41.015755+00:00
-- url     : https://prove2.me/theorems/42abba20-f59b-57a4-9f1d-b537cd446f1d
-- title:
--   Th C: tow C sig
-- statement:
--   The Th C construction uses the tow C sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCP.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCP.lean#L59-L67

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

theorem Formalism.L2.Fam.ThC.towC_sig (h : SpSig D) (t j : ℕ) (hj : j ≤ D.R.m) : ((towC D t).Xs j).IsPosDef ∧
    ∀ τ, ((towC D t).Ys j).sig τ = (D.R.r + j * t - (D.R.m - j) / 2, (D.R.m - j) / 2) := by sorry
