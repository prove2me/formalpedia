-- Prove2me | Theorems.hex_15.hex_0e.Thm_GlobalTheory_KFixIrr_TensProj_atPl_sub_smul_one
-- name    : GlobalTheory.KFixIrr.TensProj.atPl_sub_smul_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:30:01.726539+00:00
-- url     : https://prove2.me/theorems/150ed5db-128e-56ae-8f5a-c7bc6f166de3
-- title:
--   Tens Proj: at Pl sub smul one
-- statement:
--   The Tens Proj construction uses the at Pl sub smul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterPartTensorSpan.lean#L25-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterPartTensorSpan.lean#L25-L38

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_3c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPlaceActionInjective
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.TensProj
open MvPolynomial Formalism.BasicNotions.TH

theorem GlobalTheory.KFixIrr.TensProj.atPl_sub_smul_one {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V]
    (w : ι) (L : Module.End ℂ V) (c : ℂ) (T : ⨂[ℂ] _ : ι, V) :
    GlobalTheory.RealLift.atPl (V := fun _ : ι => V) w (L - c • 1) T =
      GlobalTheory.RealLift.atPl (V := fun _ : ι => V) w L T - c • T := by sorry
