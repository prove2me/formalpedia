-- Prove2me | Theorems.hex_43.hex_3c.Thm_GlobalTheory_GradedCompare_lminor_eq
-- name    : GlobalTheory.GradedCompare.lminor_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:58:59.719686+00:00
-- url     : https://prove2.me/theorems/433ca574-8984-5166-a23b-f759f70d569f
-- title:
--   Graded Compare: lminor eq
-- statement:
--   The Graded Compare construction uses the lminor eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsLnRatioMetLe.lean#L87-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsLnRatioMetLe.lean#L87-L93

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_96.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparableHermitianFormsDetBounds
import Definitions.hex_22.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLnRatioMetLe
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GradedCompare
open Matrix GlobalTheory.GradedNorm GlobalTheory.LieMet ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexOrder
variable {n : ℕ}

theorem GlobalTheory.GradedCompare.lminor_eq (M : Matrix (Fin n) (Fin n) ℂ) (k : Fin (n + 1)) :
    lminor M k = ((of fun (a : Fin n) (b : Fin k) => if a = Fin.castLE (Nat.le_of_lt_succ k.2) b then (1 : ℂ) else 0)ᴴ * M *
      of fun (a : Fin n) (b : Fin k) => if a = Fin.castLE (Nat.le_of_lt_succ k.2) b then (1 : ℂ) else 0).det := by sorry
