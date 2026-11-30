-- Prove2me | Theorems.hex_12.hex_58.Thm_GlobalTheory_FlagPoly_DiscLin_rename_swapAt_delPol
-- name    : GlobalTheory.FlagPoly.DiscLin.rename_swapAt_delPol
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:34:35.227722+00:00
-- url     : https://prove2.me/theorems/125806aa-ed40-4e65-88f3-71b4039928bf
-- title:
--   Disc Lin: rename swap At del Pol
-- statement:
--   The Disc Lin construction uses the rename swap At del Pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntisymmetricDiscriminantInvariant.lean#L30-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntisymmetricDiscriminantInvariant.lean#L30-L44

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_d9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.DiscLin
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagPoly.DiscLin.rename_swapAt_delPol (τ : ι) (a b : Fin N) (hab : a ≠ b) :
    rename (swapAt τ a b) (delPol ι N) = -delPol ι N := by sorry
