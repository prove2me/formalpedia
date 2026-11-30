-- Prove2me | Theorems.hex_44.hex_c5.Thm_PositivityTheory_Xgn_TestGroupPoint_det_val
-- name    : PositivityTheory.Xgn.TestGroupPoint.det_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:58:22.62813+00:00
-- url     : https://prove2.me/theorems/44c576b0-2325-5f69-8a39-977e8bebc6a7
-- title:
--   Test Group Point: det val
-- statement:
--   The Test Group Point construction uses the det val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValLeOfMem.lean#L104-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValLeOfMem.lean#L104-L141

import Mathlib
import Definitions.hex_61.hex_89.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MulMemPInt
import Definitions.hex_fb.hex_e5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValLeOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR PositivityTheory.HtPt.Ra
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C NNReal}
  {R : Type} [CommRing R] [Algebra R C] {I : Type} [Fintype I] [DecidableEq I]
omit [IsAlgClosed C] [CharZero C] [Fact p.Prime]

theorem PositivityTheory.Xgn.TestGroupPoint.det_val (hv : v.Integers R) {g : ℕ} (eqv : I ≃ Fin g ⊕ Fin g) (Hm : Matrix (Fin g) I R) (Eg Ei : Matrix I I R)
    (hEt : Egᵀ = -Eg) (hEi : Ei * Eg = 1) (hiso : Hm * Ei * Hmᵀ = 0) (Yy : Matrix I (Fin g) R) (c s : R)
    (hs : v (algebraMap R C s) < 1) (U : Matrix (Fin g) (Fin g) R) (hY : Hm * Yy = c • (1 + s • U)) :
    v (algebraMap R C ((Matrix.fromRows Hm (Yyᵀ * Eg)).submatrix eqv id).det) = v (algebraMap R C c) ^ g := by sorry
