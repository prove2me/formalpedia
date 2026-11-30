-- Prove2me | Theorems.hex_16.hex_af.Thm_MIPRE_Introspection_povmValue_stability_at
-- name    : MIPRE.Introspection.povmValue_stability_at
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T02:40:08.001106+00:00
-- url     : https://prove2.me/theorems/16af9ef1-0eae-47e1-a616-0695edb3d989
-- title:
--   A single changed question, with an arbitrary outcome relabelling
-- statement:
--   A statement of the module `MIPRE.Foundations.Introspection.StrategyReplacementValue` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Game-value bounds for actual question-indexed replacements. Acceptance is compared before relabelling the outcomes. This permits a common answer alphabet without assuming that same-party squared distance contracts under coarse-graining.
--
--   A single changed question, with an arbitrary outcome relabelling. All
--   other questions are literally unchanged, and the error pays at most its
--   conditional bound since the question's marginal probability is at most one.
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.Introspection
--   open Finset Matrix Classical
--   open scoped Kronecker
--   variable {X Y A B C H K : Type*}
--
--   theorem MIPRE.Introspection.povmValue_stability_at [DecidableEq X]
--       (G : Game X Y A B) (ψ : H × K → ℂ) (hψ : ‖evec ψ‖ = 1)
--       (MA RA : X → POVM A H) (MB : Y → POVM B K)
--       (q : X) (M R : POVM C H) (f : C → A)
--       (hMA : MA q = M.map f) (hRA : RA q = R.map f)
--       (hsame : ∀ x, x ≠ q → MA x = RA x)
--       (hM : IsPVM fun c => (M.mats c).val) (hR : IsPVM fun c => (R.mats c).val)
--       (hMB : ∀ y, IsPVM fun b => ((MB y).mats b).val) {δ : ℝ}
--       (hd : ∑ c, stateSqNorm ψ ((M.mats c).val - (R.mats c).val) ≤ δ) :
--       |povmValue G ψ MA MB - povmValue G ψ RA MB| ≤ 2*Real.sqrt δ
--   ```
--
--   **Formalization Note** `MIPRE.Introspection.povmValue_stability_at` is declared in `MIPRE/Foundations/Introspection/StrategyReplacementValue.lean`, lines 86–119. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Introspection/StrategyReplacementValue.lean#L86-L119

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.IntervalCases
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_44.hex_8e.Def_MIPRE_Foundations_Closeness
import Definitions.hex_08.hex_11.Def_MIPRE_Foundations_OpBound
import Definitions.hex_5a.hex_a0.Def_MIPRE_Foundations_OpBound_B
import Definitions.hex_66.hex_0b.Def_MIPRE_Foundations_StateDistance
import Definitions.hex_06.hex_9d.Def_MIPRE_Foundations_StateDistance_B
import Definitions.hex_22.hex_57.Def_MIPRE_Foundations_POVMValue
import Definitions.hex_6f.hex_54.Def_MIPRE_Foundations_Sign
import Definitions.hex_88.hex_14.Def_MIPRE_Foundations_CrossConsistency
import Definitions.hex_26.hex_fb.Def_MIPRE_Foundations_CrossConsistency_B
import Definitions.hex_11.hex_4a.Def_MIPRE_Foundations_PVM
import Definitions.hex_f7.hex_ce.Def_MIPRE_Foundations_PVM_B
import Definitions.hex_39.hex_6c.Def_MIPRE_Foundations_Commutation
import Definitions.hex_98.hex_26.Def_MIPRE_Foundations_Dilation
import Definitions.hex_8b.hex_2e.Def_MIPRE_Foundations_Expanded
import Definitions.hex_65.hex_e6.Def_MIPRE_Foundations_LowDegree_SchwartzZippel
import Definitions.hex_c1.hex_af.Def_MIPRE_Foundations_LowDegree_Anticomm
import Definitions.hex_19.hex_15.Def_MIPRE_Foundations_Weyl
import Definitions.hex_20.hex_9a.Def_MIPRE_Foundations_Parseval
import Definitions.hex_c6.hex_1c.Def_MIPRE_Foundations_Linearity
import Definitions.hex_d3.hex_02.Def_MIPRE_Foundations_Sandwich
import Definitions.hex_a6.hex_42.Def_MIPRE_Foundations_Pasting
import Definitions.hex_0d.hex_25.Def_MIPRE_Foundations_POVMMix
import Definitions.hex_e8.hex_5c.Def_MIPRE_Foundations_POVMMix_B
import Definitions.hex_01.hex_d9.Def_MIPRE_Foundations_Swap
import Definitions.hex_57.hex_42.Def_MIPRE_Foundations_Introspection_ValueStability

open MIPRE
open MIPRE.Introspection
open Finset Matrix Classical
open scoped Kronecker
set_option linter.unusedSectionVars false
variable {X Y A B C H K : Type*}
  [Fintype X] [Fintype Y] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]

theorem MIPRE.Introspection.povmValue_stability_at [DecidableEq X]
    (G : Game X Y A B) (ψ : H × K → ℂ) (hψ : ‖evec ψ‖ = 1)
    (MA RA : X → POVM A H) (MB : Y → POVM B K)
    (q : X) (M R : POVM C H) (f : C → A)
    (hMA : MA q = M.map f) (hRA : RA q = R.map f)
    (hsame : ∀ x, x ≠ q → MA x = RA x)
    (hM : IsPVM fun c => (M.mats c).val) (hR : IsPVM fun c => (R.mats c).val)
    (hMB : ∀ y, IsPVM fun b => ((MB y).mats b).val) {δ : ℝ}
    (hd : ∑ c, stateSqNorm ψ ((M.mats c).val - (R.mats c).val) ≤ δ) :
    |povmValue G ψ MA MB - povmValue G ψ RA MB| ≤ 2*Real.sqrt δ := by sorry
