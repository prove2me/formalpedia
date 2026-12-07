-- Prove2me | Theorems.hex_34.hex_af.Thm_GlobalTheory_WeilSchrodinger_DblTarget_resEta_one_dblSp
-- name    : GlobalTheory.WeilSchrodinger.DblTarget.resEta_one_dblSp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:29:23.475312+00:00
-- url     : https://prove2.me/theorems/34af8e4e-5412-5939-a6c8-c7af9e6af4ae
-- title:
--   Dbl Target: res Eta one dbl Sp
-- statement:
--   The Dbl Target construction uses the res Eta one dbl Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousUgReindex.lean#L249-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousUgReindex.lean#L249-L261

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_cb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUgReindex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (incM)
open GlobalTheory GlobalTheory.WeilSchrodinger GlobalTheory.WeilSchrodinger.DblTarget
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.WeilSchrodinger.DblTarget.resEta_one_dblSp (T : HSp D) {χ : (AE D)ˣ →* Circle} {k : ℕ} (hr : ResEta D χ k) :
    ResEta D 1 (GlobalTheory.Doubling.dblSp T).rank := by sorry
