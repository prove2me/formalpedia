-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.ker_gammaRed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:06:47.693705+00:00
-- url     : https://prove2.me/submissions/183158c5-3f6f-4ff8-9c81-885eb6814288

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_0b.hex_07.Thm_GroundTheory_PAdicHodge_ExtRobba_exists_eq_gammaPi_mul
import Theorems.hex_43.hex_52.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaRed_gammaPi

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
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
include hϖ
include hϖ
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution : RingHom.ker (gammaRed p ι) = span {gammaPi p ι ϖ} := by
  ext x
  rw [RingHom.mem_ker]
  constructor
  · intro hx
    obtain ⟨y, rfl, -⟩ := exists_eq_gammaPi_mul p ι hϖ hx
    exact mem_span_singleton'.2 ⟨y, mul_comm _ _⟩
  · intro hx
    obtain ⟨y, rfl⟩ := mem_span_singleton'.1 hx
    rw [map_mul, gammaRed_gammaPi p ι hϖ, mul_zero]
end GroundTheory.PAdicHodge.ExtRobba
