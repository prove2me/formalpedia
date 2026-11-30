-- Prove2me | solution 1 for GlobalTheory.FlagFrame.mContDiffAt_quotGram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:03:51.91705+00:00
-- url     : https://prove2.me/submissions/028bf067-ea21-4a06-ae52-f19375cf6bb9

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists
import Theorems.hex_39.hex_20.Thm_GlobalTheory_HermFrame_IsHermFrame_sub
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_HermFrame_IsPosFrame_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlagFrame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.FlagFrame
theorem _root_.solution {m l : Type} [Fintype m] [DecidableEq m] [Fintype l]
    [DecidableEq l] {S : E → Matrix (m ⊕ l) (m ⊕ l) ℂ} {y : E} {k : WithTop ℕ∞}
    (h : MContDiffAt k S y) (hu : IsUnit (subGram (S y)).det) :
    MContDiffAt k (fun x => quotGram (S x)) y := by
  show MContDiffAt k (fun x => (S x).submatrix Sum.inr Sum.inr -
    (S x).submatrix Sum.inr Sum.inl * ((S x).submatrix Sum.inl Sum.inl)⁻¹ *
      (S x).submatrix Sum.inl Sum.inr) y
  exact (h.submatrix _ _).sub (((h.submatrix _ _).mul ((h.submatrix _ _).inv hu)).mul
    (h.submatrix _ _))
end GlobalTheory.FlagFrame
