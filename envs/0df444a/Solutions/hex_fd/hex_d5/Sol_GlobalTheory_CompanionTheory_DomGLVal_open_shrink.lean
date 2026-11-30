-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DomGLVal.open_shrink
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:21:14.145207+00:00
-- url     : https://prove2.me/submissions/f12aa4bb-4688-415e-8981-01da47ba7d51

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
import Theorems.hex_b8.hex_3b.Thm_GlobalTheory_CompanionTheory_DomGLVal_ev_mat
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DomGLVal
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
open Filter Topology
namespace GlobalTheory.CompanionTheory.DomGLVal
theorem _root_.solution (U : Set (GL (Fin n) L)) (hU : IsOpen U) (h1 : (1 : GL (Fin n) L) ∈ U) :
    ∃ m : ℕ, ∀ g : GL (Fin n) L,
      (∀ a b, Valued.v ((g : Matrix (Fin n) (Fin n) L) a b - (1 : Matrix (Fin n) (Fin n) L) a b) ≤ cc ^ m) →
      (∀ a b, Valued.v (((g⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a b -
        (1 : Matrix (Fin n) (Fin n) L) a b) ≤ cc ^ m) → g ∈ U := by
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
  have hΦ : Continuous (fun p : Matrix (Fin n) (Fin n) L × Matrix (Fin n) (Fin n) L =>
      (p.1, MulOpposite.op p.2)) := continuous_fst.prodMk (MulOpposite.continuous_op.comp continuous_snd)
  have hmem : ((1 : Matrix (Fin n) (Fin n) L), (1 : Matrix (Fin n) (Fin n) L)) ∈ (fun p :
      Matrix (Fin n) (Fin n) L × Matrix (Fin n) (Fin n) L => (p.1, MulOpposite.op p.2)) ⁻¹' W := by
    have h2 : Units.embedProduct (Matrix (Fin n) (Fin n) L) (1 : GL (Fin n) L) ∈ W := h1
    rw [map_one] at h2
    exact h2
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 ((hW.preimage hΦ).mem_nhds hmem)
  obtain ⟨m, hmA, hmB⟩ := ((ev_mat A hA).and (ev_mat B hB)).exists
  refine ⟨m, fun g c1 c2 => ?_⟩
  exact hAB (Set.mk_mem_prod (hmA _ c1) (hmB _ c2))
end GlobalTheory.CompanionTheory.DomGLVal
