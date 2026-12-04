-- Prove2me | Theorems.hex_3a.hex_e2.Thm_GlobalTheory_PMon_Twist_fr_mul_of_fixed
-- name    : GlobalTheory.PMon.Twist.fr_mul_of_fixed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:48:15.911773+00:00
-- url     : https://prove2.me/theorems/3ae24054-5164-5d94-a1a3-fa5ef712c8fa
-- title:
--   Twist: fr mul of fixed
-- statement:
--   The Twist construction uses the fr mul of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTateTwistTotalWeightZeroProof.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTateTwistTotalWeightZeroProof.lean#L16-L24

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_98.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLubinTateCharacterUnramifiedPeriodStatement
import Definitions.hex_d5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScalGLCommute
import Definitions.hex_bb.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasHodgeTateWeightFrameCharacterTwistStatement
import Definitions.hex_a5.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateTwistTotalWeightZeroProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Twist
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.PMon.Twist.fr_mul_of_fixed (r N : ℕ) (c : ↥(MaximalUnramifiedExtension l)) (h : fr l r c = c) : fr l (r * N) c = c := by sorry
