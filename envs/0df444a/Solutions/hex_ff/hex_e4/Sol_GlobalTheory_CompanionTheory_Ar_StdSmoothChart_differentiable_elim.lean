-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.StdSmoothChart.differentiable_elim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:37:42.377662+00:00
-- url     : https://prove2.me/submissions/5571d305-f6c1-4817-9182-caed44818cf0

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_ac.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitFunctionHolomorphicStatement
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_fa.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChart
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.StdSmoothChart
open MvPolynomial
variable {σ : Type} [Fintype σ] {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.StdSmoothChart
theorem _root_.solution :
    Differentiable ℂ (fun z : Fin g → ℂ => (Sum.elim 0 z : σ ⊕ Fin g → ℂ)) := by
  refine differentiable_pi.2 ?_
  rintro (j | c)
  · simpa using differentiable_const (0 : ℂ)
  · simpa using differentiable_apply c
end GlobalTheory.CompanionTheory.Ar.StdSmoothChart
