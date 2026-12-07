-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.LCG.card_quot_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:36:31.064474+00:00
-- url     : https://prove2.me/submissions/98d926d6-5d72-4fc2-b6b9-18cefac3eef9

import Mathlib
import Definitions.hex_0d.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_IndexDefs
import Definitions.hex_f5.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_IndexOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LCG
variable {E : Type} [Field E] [NumberField E]
theorem solution {M : Type*} [AddCommGroup M] [Module (𝓞 E) M] (S B : Submodule (𝓞 E) M) :
    Nat.card (B ⧸ S.comap B.subtype) = S.toAddSubgroup.relIndex B.toAddSubgroup := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
