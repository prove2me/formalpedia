-- Prove2me | Theorems.hex_48.hex_b7.Thm_GlobalTheory_RowDivMem_proj_rowAct
-- name    : GlobalTheory.RowDivMem.proj_rowAct
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:54:47.069358+00:00
-- url     : https://prove2.me/theorems/48b7cbe3-5401-5fd0-97a5-f512f8077a52
-- title:
--   Row Div Mem: proj row Act
-- statement:
--   The Row Div Mem construction uses the proj row Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerRowOperatorMemDualWeylEndSubalgebra.lean#L162-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerRowOperatorMemDualWeylEndSubalgebra.lean#L162-L173

import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_16.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerRowOperatorMemDualWeylEndSubalgebra
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d5.hex_cd.Thm_GlobalTheory_LiftsToDetOne_transvection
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

theorem GlobalTheory.RowDivMem.proj_rowAct (a b : Fin N) (hab : a ≠ b) (k : ℕ) (w : Fin N → ℕ) (f : MvPolynomial (Fin N × Fin N) O)
    (hf : IsWeightedHomogeneous (rowW N N) f w) :
    weightedHomogeneousComponent (rowW N N) (shiftW a b k w) (rowAct O (Matrix.transvection b a (1 : O)) f) =
      rowDiv O a b k f := by sorry
