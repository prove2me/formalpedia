-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.det_extM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:57:07.076153+00:00
-- url     : https://prove2.me/submissions/85a4abd7-e45c-4e9a-9476-039e2a607417

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
import Theorems.hex_87.hex_7e.Thm_GlobalTheory_CompanionTheory_JSBound_det_eq_submatrix
import Theorems.hex_71.hex_5c.Thm_GlobalTheory_CompanionTheory_JSBound_extM_submatrix
import Theorems.hex_56.hex_37.Thm_GlobalTheory_CompanionTheory_JSBound_extM_row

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
theorem _root_.solution {k : ℕ} (hk : k + 1 ≤ n) (t : Matrix (Fin (k + 1)) (Fin (k + 1)) F) :
    (extM n t).det = t.det := by
  rw [det_eq_submatrix hk (extM n t) (fun i j hi => extM_row t i j hi), extM_submatrix hk]
end GlobalTheory.CompanionTheory.JSBound
