-- Prove2me | Theorems.hex_1c.hex_ca.Thm_GlobalTheory_RowDivMem_PSh_rowGen
-- name    : GlobalTheory.RowDivMem.PSh_rowGen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T13:06:06.869431+00:00
-- url     : https://prove2.me/theorems/1cca76e1-acdd-5f53-bbfc-735194af17dc
-- title:
--   Row Div Mem: PSh row Gen
-- statement:
--   The Row Div Mem construction uses the PSh row Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerRowOperatorMemDualWeylEndSubalgebra.lean#L87-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerRowOperatorMemDualWeylEndSubalgebra.lean#L87-L101

import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_16.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerRowOperatorMemDualWeylEndSubalgebra
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowDivMem
variable {O : Type} [CommRing O] {N : ℕ}

theorem GlobalTheory.RowDivMem.PSh_rowGen (a b : Fin N) (hab : a ≠ b) (u : Fin N → ℤ) (f : MvPolynomial (Fin N × Fin N) O)
    (hf : IsWeightedHomogeneous (wZ N) f u) : PSh a b u (rowGen O a b f) := by sorry
