-- Prove2me | Theorems.hex_36.hex_2e.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpSymmetry_columns_disjoint
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.signedLpSymmetry_columns_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:59:43.461058+00:00
-- url     : https://prove2.me/theorems/362e99e6-5876-4fbc-9244-9c5e9bbd9d8d
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: signed Lp Symmetry columns disjoint
-- statement:
--   Distinct columns of a frozen signed `ell_p` symmetry have disjoint
--   coordinate support.  The proof differentiates the preserved `p`-power twice
--   at a coordinate vector; this avoids importing a packaged Lamperti theorem.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryClassification.lean#L50-L88
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryClassification.lean#L50-L88

import Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.signedLpSymmetry_columns_disjoint {p : ℝ} (hp : 2 < p)
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual)
    {i j : Fin d} (hij : i ≠ j) (k : Fin d) :
    Q (coordinateUnit i) k = 0 ∨ Q (coordinateUnit j) k = 0 := by sorry
