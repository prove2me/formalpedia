-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.pn_nbhd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:52:47.460826+00:00
-- url     : https://prove2.me/submissions/a2fd5a94-5a7a-4f91-97b7-78dc0b3ae544

import Definitions.hex_9f.hex_bd.Def_Development_EtaleCohomology_EtaleTrace_GenOutGluePf
import Definitions.hex_93.hex_0c.Def_Development_EtaleCohomology_EtaleTrace_GenOnAgreePf
import Theorems.hex_de.hex_c0.Thm_LateralTheory_EtaleTrace_Cov_pn_cover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
variable {k : Type} [Field k] {N : ℕ}
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution (y : PN k N) (W : (PN k N).Opens) (hy : y ∈ W) :
    ∃ n, 0 < n ∧ ∃ F ∈ homogeneousSubmodule (Fin (N + 1)) k n,
      y ∈ Proj.basicOpen (homogeneousSubmodule (Fin (N + 1)) k) F ∧
      Proj.basicOpen (homogeneousSubmodule (Fin (N + 1)) k) F ≤ W := by
  obtain ⟨_, ⟨f, rfl⟩, hyf, hfW⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.1 (Proj.isBasis_basicOpen (homogeneousSubmodule (Fin (N + 1)) k))) hy
  rw [Proj.basicOpen_eq_iSup_proj] at hyf
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hyf
  obtain ⟨i, hi⟩ := pn_cover y
  refine ⟨1 + j, by omega, X i * GradedRing.proj (homogeneousSubmodule (Fin (N + 1)) k) j f,
    SetLike.mul_mem_graded (isHomogeneous_X k i) ?_, ?_, ?_⟩
  · rw [GradedRing.proj_apply]; exact Submodule.coe_mem _
  · rw [Proj.basicOpen_mul]; exact ⟨hi, hj⟩
  · refine le_trans ?_ hfW
    rw [Proj.basicOpen_mul, Proj.basicOpen_eq_iSup_proj _ f]
    exact inf_le_right.trans (le_iSup (fun i => Proj.basicOpen _ (GradedRing.proj _ i f)) j)
end LateralTheory.EtaleTrace.Cov
