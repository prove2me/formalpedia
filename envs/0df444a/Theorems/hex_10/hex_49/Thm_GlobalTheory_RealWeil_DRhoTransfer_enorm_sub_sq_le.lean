-- Prove2me | Theorems.hex_10.hex_49.Thm_GlobalTheory_RealWeil_DRhoTransfer_enorm_sub_sq_le
-- name    : GlobalTheory.RealWeil.DRhoTransfer.enorm_sub_sq_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:55:15.777978+00:00
-- url     : https://prove2.me/theorems/10495506-8877-5c80-8bb7-67ef4d9bb1a6
-- title:
--   DRho Transfer: enorm sub sq le
-- statement:
--   The DRho Transfer construction uses the enorm sub sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivedActionIntertwinesOfGroup.lean#L96-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivedActionIntertwinesOfGroup.lean#L96-L101

import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedSpaceVecPairAsAdeles
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedLineDerivMemWeylAlg
import Definitions.hex_29.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSchwartzTranslate
import Definitions.hex_4d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivedActionIntertwinesOfGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix ENNReal Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open Complex SchwartzMap
open scoped Real RealInnerProductSpace Topology
open GlobalTheory GlobalTheory.RealWeil GlobalTheory.RealWeil.DRhoTransfer
variable {l : Type} [Fintype l]

theorem GlobalTheory.RealWeil.DRhoTransfer.enorm_sub_sq_le (a b : ℂ) : ‖a - b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by sorry
