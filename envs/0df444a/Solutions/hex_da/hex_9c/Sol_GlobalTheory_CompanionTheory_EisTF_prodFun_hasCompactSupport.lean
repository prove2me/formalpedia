-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisTF.prodFun_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:06:53.959392+00:00
-- url     : https://prove2.me/submissions/d36dab57-a130-4531-b1e5-13aed58b7db8

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_02.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdFunHasCompactSupport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical ContDiff
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTF
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]
namespace GlobalTheory.CompanionTheory.EisTF
theorem _root_.solution {κ : Type} [Fintype κ]
    {F : {w : InfinitePlace k // w.IsReal} → (κ → ℝ) → ℝ}
    {G : (κ → ℂ) → ℝ} (hF : ∀ w, HasCompactSupport (F w)) (hG : HasCompactSupport G) :
    HasCompactSupport (prodFun F G) := by
  classical
  let Φ : ({w : InfinitePlace k // w.IsReal} → κ → ℝ) × ({w : InfinitePlace k // w.IsComplex} → κ → ℂ) →
      (κ → mixedSpace k) := fun p j => (fun w => p.1 w j, fun w => p.2 w j)
  have hΦ : Continuous Φ := by fun_prop
  refine HasCompactSupport.intro (((isCompact_univ_pi fun w => (hF w).isCompact).prod
    (isCompact_univ_pi fun _ : {w : InfinitePlace k // w.IsComplex} => hG.isCompact)).image hΦ) ?_
  intro x hx
  by_contra h
  apply hx
  refine ⟨(fun w j => (x j).1 w, fun w j => (x j).2 w), ?_, rfl⟩
  unfold prodFun at h
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  rw [Finset.prod_ne_zero_iff] at h1 h2
  exact ⟨fun w _ => subset_tsupport _ (h1 w (Finset.mem_univ _)),
    fun w _ => subset_tsupport _ (h2 w (Finset.mem_univ _))⟩
end GlobalTheory.CompanionTheory.EisTF
