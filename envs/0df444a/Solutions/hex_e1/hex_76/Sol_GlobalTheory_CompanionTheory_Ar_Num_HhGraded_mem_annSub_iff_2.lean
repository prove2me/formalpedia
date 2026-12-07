-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Num.HhGraded.mem_annSub_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:46:58.650487+00:00
-- url     : https://prove2.me/submissions/2fd2ea34-3236-4af6-b7ba-e05b01441b0a

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_b1.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeCoordinateGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.HhGraded
open GlobalTheory.CompanionTheory.Ar.Num
theorem solution {Ω : Type} [Field Ω] {n k : ℕ} (l : Fin n → Ω) :
    l ∈ annSub Ω n k ↔ ∀ j : Fin n, (j : ℕ) < k → l j = 0 := by 
  exact Iff.rfl
