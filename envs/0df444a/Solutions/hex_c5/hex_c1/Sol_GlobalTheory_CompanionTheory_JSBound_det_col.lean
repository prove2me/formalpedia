-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.det_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:57:36.623853+00:00
-- url     : https://prove2.me/submissions/fba0fe9c-9858-4e7d-956e-6e2616714b9c

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
import Theorems.hex_b6.hex_12.Thm_GlobalTheory_CompanionTheory_JSBound_col_coe
import Theorems.hex_7d.hex_d7.Thm_GlobalTheory_CompanionTheory_JSBound_col_upper
import Theorems.hex_72.hex_8c.Thm_GlobalTheory_CompanionTheory_JSBound_col_diag
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound
variable {F : Type} [Field F] {n : ℕ}
namespace GlobalTheory.CompanionTheory.JSBound
theorem _root_.solution (k : ℕ) (x : Fin (k + 1) → F) :
    ((col n k x : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det = 1 := by
  rw [col_coe]
  exact (Matrix.det_of_isUpperTriangular (fun i j hij => col_upper k x hij)).trans
    (Finset.prod_eq_one (fun i _ => col_diag k x i))
end GlobalTheory.CompanionTheory.JSBound
