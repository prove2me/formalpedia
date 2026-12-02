-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.mul_natCast_tmul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:58:42.615744+00:00
-- url     : https://prove2.me/submissions/c3d0d8b0-9b6b-47ad-ae9f-6834ce23e0d1

import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L)
theorem _root_.solution (a : WittOver p ι) (o : normInteger K) (n : ℕ) :
    (a * (n : WittOver p ι)) ⊗ₜ o = a ⊗ₜ[WittVector p (IsLocalRing.ResidueField (normInteger K))] ((n : normInteger K) * o)  := by
  first
    | (rw [← nsmul_eq_mul', TensorProduct.smul_tmul, nsmul_eq_mul]; done)
    | (rw [mul_comm, ← nsmul_eq_mul, TensorProduct.smul_tmul, nsmul_eq_mul]; done)
    | (simp [← nsmul_eq_mul, TensorProduct.smul_tmul'])
    | (rw [← nsmul_eq_mul', TensorProduct.smul_tmul]; simp [nsmul_eq_mul])

