-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.Phi_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:17:40.298802+00:00
-- url     : https://prove2.me/submissions/70cdb2d5-e7d3-46aa-bff3-4d9482806bc4

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_8d.hex_a5.Def_ReciprocityTheory_DualLattices_EigenLengthProductStatementHolds
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_14.hex_25.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ComapFgOfValuationRing
import Definitions.hex_20.hex_f7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj
import Definitions.hex_68.hex_fd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbTriang
import Definitions.hex_b7.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbAflat
import Theorems.hex_44.hex_a4.Thm_PositivityTheory_HtPt_Rb_Phi_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {F : Type} [Field F] {N : Type} [AddCommGroup N] [Module F N]
variable {p f n : ℕ} {b : Module.Basis (Fin n) F N} {σ : MulChar F R}
namespace PositivityTheory.HtPt.Rb
theorem _root_.solution (l : Fin n × Fin f → R) (s : Fin f) (hl : ∀ j, j.2 ≠ s → l j = 0) (a : F)
    (x : N) : Phi C p f b σ l (a • x) =
      algebraMap R C ((σ ^ p ^ (s : ℕ)) a) * Phi C p f b σ l x := by
  rw [Phi_apply, Phi_apply, ← map_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j.2 = s
  · rw [h, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
    ring
  · rw [hl j h]
    simp
end PositivityTheory.HtPt.Rb
