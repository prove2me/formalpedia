-- Prove2me | solution 1 for GlobalTheory.LieFilt.IntForm.blockUni_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:13:49.08229+00:00
-- url     : https://prove2.me/submissions/638ea660-52f9-4f44-97ef-ab0da0bc1edc

import Mathlib
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_e6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRegularAdaptedLocal
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt
set_option autoImplicit false
open GlobalTheory GlobalTheory.LieFilt GlobalTheory.LieFilt.IntForm
variable {κ : Type} [Fintype κ] (bl : κ → ℕ)
namespace GlobalTheory.LieFilt.IntForm
theorem _root_.solution {R : Type} [CommRing R] {M N : Matrix κ κ R} (hM : BlockUni bl M) (hN : BlockUni bl N) :
    BlockUni bl (M * N) := by
  intro z z' h
  have : ∀ y, M z y * N y z' = (1 : Matrix κ κ R) z y * (1 : Matrix κ κ R) y z' := by
    intro y
    by_cases h1 : bl y < bl z'
    · have hne : z ≠ y := by rintro rfl; exact h h1
      rw [hM z y (by omega), Matrix.one_apply_ne hne, zero_mul, zero_mul]
    · rw [hN y z' h1]
      by_cases h2 : y = z'
      · subst h2; rw [hM z y h]
      · rw [Matrix.one_apply_ne h2, mul_zero, mul_zero]
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun y _ => this y, ← Matrix.mul_apply, Matrix.mul_one]
end GlobalTheory.LieFilt.IntForm
