-- Prove2me | solution 1 for GlobalTheory.T.exists_block_unipotent_triangularizing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:17:41.259418+00:00
-- url     : https://prove2.me/submissions/a962c4d1-bbba-4bda-8b60-98ea5912f7f3

import Mathlib
import Definitions.hex_b2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockUnipotentTriangularizing
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_61.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockUnipotentTriangularizingStatement
import Theorems.hex_07.hex_fc.Thm_GlobalTheory_LieFilt_exists_blockUni_mul_eq_zero
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] {κ : Type} [Fintype κ] (bl : κ → ℕ) {g : ℕ} (P : Matrix (Fin g) κ R) (w : κ ≃ Fin g),
    (∀ k : ℕ, IsUnit (minor bl w k P)) →
    ∃ Q : Matrix κ κ R, BlockUni bl Q ∧ Q.det = 1 ∧ ∀ z z', bl z < bl z' → (P * Q) (w z) z' = 0 := by
  first | exact @GlobalTheory.LieFilt.exists_blockUni_mul_eq_zero | exact GlobalTheory.LieFilt.exists_blockUni_mul_eq_zero | (intros; apply GlobalTheory.LieFilt.exists_blockUni_mul_eq_zero <;> assumption)
end _root_.GlobalTheory.T
