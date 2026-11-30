-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.proj_Phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:03:10.636825+00:00
-- url     : https://prove2.me/submissions/1f6dc372-a589-4e07-afb9-7ef1eecda47d

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_8d.hex_a5.Def_ReciprocityTheory_DualLattices_EigenLengthProductStatementHolds
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_14.hex_25.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ComapFgOfValuationRing
import Definitions.hex_20.hex_f7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj
import Definitions.hex_68.hex_fd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbTriang
import Definitions.hex_b7.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbAflat
import Theorems.hex_ec.hex_0d.Thm_PositivityTheory_HtPt_Rb_Phi_eigen
import Theorems.hex_c6.hex_de.Thm_PositivityTheory_HtPt_Rb_sum_cut
import Theorems.hex_91.hex_09.Thm_PositivityTheory_HtPt_Rb_cut_supp
import Theorems.hex_fd.hex_1f.Thm_PositivityTheory_HtPt_Rb_projL_apply
import Theorems.hex_f0.hex_bd.Thm_PositivityTheory_HtPt_Rb_proj_eigen_ne
import Theorems.hex_d4.hex_5e.Thm_PositivityTheory_HtPt_Rb_proj_eigen_self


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
theorem _root_.solution [Fintype F] [DecidableEq F] [IsDomain R] (h0 : (Fintype.card Fˣ : C) ≠ 0)
    (hinj : ∀ s t : Fin f, σ ^ p ^ (s : ℕ) = σ ^ p ^ (t : ℕ) → s = t)
    (l : Fin n × Fin f → R) (s : Fin f) :
    proj (σ ^ p ^ (s : ℕ)) (Phi C p f b σ l) = Phi C p f b σ (cut s l) := by
  conv_lhs => rw [← sum_cut l, map_sum, ← projL_apply, map_sum]
  rw [Finset.sum_eq_single s]
  · exact proj_eigen_self h0 _ _ (Phi_eigen _ s (cut_supp s l))
  · intro t _ ht
    exact proj_eigen_ne (fun h => ht (hinj _ _ h).symm) _ (Phi_eigen _ t (cut_supp t l))
  · simp
end PositivityTheory.HtPt.Rb
