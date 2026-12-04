-- Prove2me | solution 2 for GlobalTheory.T.iota_multi_change_of_basis_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:49:47.945155+00:00
-- url     : https://prove2.me/submissions/2fcf80a5-b9e0-4b24-b3bf-378f1ea77040

import Mathlib
import Definitions.hex_20.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiChangeOfBasisDet
import Mathlib
import Definitions.hex_ac.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiChangeOfBasisDetStatement
import Theorems.hex_b2.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Lat_wedge_matrix_mul_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (n : ℕ) (e : Fin n → V) (P : Matrix (Fin n) (Fin n) Ω), exteriorPower.ιMulti Ω n (fun i => ∑ j, P i j • e j) = P.det • exteriorPower.ιMulti Ω n e := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Lat.wedge_matrix_mul_family | exact GlobalTheory.CompanionTheory.Ar.Lat.wedge_matrix_mul_family | (intros; apply GlobalTheory.CompanionTheory.Ar.Lat.wedge_matrix_mul_family <;> assumption)
end _root_.GlobalTheory.T
