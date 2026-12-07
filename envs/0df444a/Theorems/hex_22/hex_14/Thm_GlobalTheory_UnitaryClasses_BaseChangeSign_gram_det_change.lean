-- Prove2me | Theorems.hex_22.hex_14.Thm_GlobalTheory_UnitaryClasses_BaseChangeSign_gram_det_change
-- name    : GlobalTheory.UnitaryClasses.BaseChangeSign.gram_det_change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:20:40.842326+00:00
-- url     : https://prove2.me/theorems/2214441f-d91d-5bc6-bf4c-96d63098021e
-- title:
--   Base Change Sign: gram det change
-- statement:
--   The Base Change Sign construction uses the gram det change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramKernelSignNonsplitBaseChangeEq.lean#L19-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramKernelSignNonsplitBaseChangeEq.lean#L19-L45

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramKernelSignNonsplitBaseChangeEq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.UnitaryClasses GlobalTheory.UnitaryClasses.BaseChangeSign
variable {L : Type} [Field L] (τ : L →+* L) {n : ℕ}

theorem GlobalTheory.UnitaryClasses.BaseChangeSign.gram_det_change (J : Matrix (Fin n) (Fin n) L) (V : Submodule L (Fin n → L)) {ι : Type} [Fintype ι]
    [DecidableEq ι] (c b : Module.Basis ι L V) :
    (Matrix.of fun i j => hform τ J (b i).1 (b j).1).det =
      τ (c.toMatrix b).det * (Matrix.of fun i j => hform τ J (c i).1 (c j).1).det * (c.toMatrix b).det := by sorry
