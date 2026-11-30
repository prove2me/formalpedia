-- Prove2me | Theorems.hex_14.hex_e1.Thm_GlobalTheory_FlagPoly_DiscLin_rename_swapAt_sum
-- name    : GlobalTheory.FlagPoly.DiscLin.rename_swapAt_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:34:37.352875+00:00
-- url     : https://prove2.me/theorems/14e1c5be-6203-4f93-97bb-13e2bf972ada
-- title:
--   Disc Lin: rename swap At sum
-- statement:
--   The Disc Lin construction uses the rename swap At sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntisymmetricDiscriminantInvariant.lean#L46-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntisymmetricDiscriminantInvariant.lean#L46-L60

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

theorem GlobalTheory.FlagPoly.DiscLin.rename_swapAt_sum (τ t : ι) (a b : Fin N) (p : Fin N → Prop) [DecidablePred p]
    (hp : p a ↔ p b) :
    rename (swapAt τ a b) (∑ i ∈ Finset.univ.filter p, (X (t, i) : Pol ι N) ^ 1) =
      ∑ i ∈ Finset.univ.filter p, (X (t, i) : Pol ι N) ^ 1 := by sorry
