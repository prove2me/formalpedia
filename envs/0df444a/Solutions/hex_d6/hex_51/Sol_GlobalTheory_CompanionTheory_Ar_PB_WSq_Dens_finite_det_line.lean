-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Dens.finite_det_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:50:02.018163+00:00
-- url     : https://prove2.me/submissions/e58ba14c-d5a7-4f7c-bc0b-26be2be6ef10

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_68.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftToLogResolutionAnalytic
import Definitions.hex_e1.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseMetricVectorLogResolution
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Dens
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Dens
theorem _root_.solution {κ : Type} [Fintype κ] [DecidableEq κ] (A B : Matrix κ κ ℂ) (hB : B.det ≠ 0) :
    {s : ℂ | ((1 - s) • A + s • B).det = 0}.Finite := by
  let Q : Matrix κ κ (Polynomial ℂ) := fun a b =>
    (1 - Polynomial.X) * Polynomial.C (A a b) + Polynomial.X * Polynomial.C (B a b)
  have ev : ∀ s : ℂ, Q.det.eval s = ((1 - s) • A + s • B).det := by
    intro s
    have := RingHom.map_det (Polynomial.evalRingHom s) Q
    rw [Polynomial.coe_evalRingHom] at this
    rw [this]
    congr 1
    ext a b
    show Polynomial.eval s (Q a b) = _
    simp [Q]
    exact mul_comm _ _
  have hne : Q.det ≠ 0 := by
    intro h0
    have := ev 1
    rw [h0] at this
    simp at this
    exact hB this.symm
  refine (Q.det.roots.toFinset.finite_toSet).subset ?_
  intro s hs
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, ev]
  exact hs
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Dens
