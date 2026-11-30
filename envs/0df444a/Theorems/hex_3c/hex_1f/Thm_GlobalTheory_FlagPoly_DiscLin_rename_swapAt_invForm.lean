-- Prove2me | Theorems.hex_3c.hex_1f.Thm_GlobalTheory_FlagPoly_DiscLin_rename_swapAt_invForm
-- name    : GlobalTheory.FlagPoly.DiscLin.rename_swapAt_invForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:34:27.048798+00:00
-- url     : https://prove2.me/theorems/3c1f3744-66cf-427e-968e-9170a4b2bd8b
-- title:
--   Disc Lin: rename swap At inv Form
-- statement:
--   The Disc Lin construction uses the rename swap At inv Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntisymmetricDiscriminantInvariant.lean#L62-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntisymmetricDiscriminantInvariant.lean#L62-L70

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

theorem GlobalTheory.FlagPoly.DiscLin.rename_swapAt_invForm (j : ℕ) (al be : ι → ℝ) (τ : ι) (a b : Fin N)
    (h1 : (b : ℕ) = a + 1) (h2 : (b : ℕ) ≠ j) :
    rename (swapAt τ a b) (invForm (N := N) j al be) = invForm j al be := by sorry
