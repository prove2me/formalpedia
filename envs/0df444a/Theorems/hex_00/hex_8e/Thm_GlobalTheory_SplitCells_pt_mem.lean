-- Prove2me | Theorems.hex_00.hex_8e.Thm_GlobalTheory_SplitCells_pt_mem
-- name    : GlobalTheory.SplitCells.pt_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:50:40.004625+00:00
-- url     : https://prove2.me/theorems/008ec98c-3fbc-569b-b5c2-adcd7bdc70c9
-- title:
--   Split Cells: pt mem
-- statement:
--   The Split Cells construction uses the pt mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AffineChartOfLeftInverseMatrix.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AffineChartOfLeftInverseMatrix.lean#L72-L76

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_0a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineChartOfLeftInverseMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
open MvPolynomial GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.SplitCells
variable {R : Type} [CommRing R] {N r : ℕ}
variable {Q : Matrix (Fin (N + 1)) (Fin (r + 1)) R} {Q' : Matrix (Fin (r + 1)) (Fin (N + 1)) R} (h : Q' * Q = 1)
include h
omit h

theorem GlobalTheory.SplitCells.pt_mem {m A : Type} [CommRing A] (c : R →+* A) (w : Fin (N + 1) → A) (hw) (y : Sp A)
    (M : Matrix m (Fin (N + 1)) R) (k : m) :
    pt c w hw y ∈ Proj.basicOpen (grading R N) (lin (M k)) ↔ (M.map c).mulVec w k ∉ y.asIdeal := by sorry
