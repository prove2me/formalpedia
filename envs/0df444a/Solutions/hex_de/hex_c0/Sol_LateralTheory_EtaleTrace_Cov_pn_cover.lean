-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.pn_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:45:59.21982+00:00
-- url     : https://prove2.me/submissions/e17a83d6-2820-4880-9802-1d18544366a4

import Definitions.hex_9f.hex_bd.Def_Development_EtaleCohomology_EtaleTrace_GenOutGluePf
import Definitions.hex_93.hex_0c.Def_Development_EtaleCohomology_EtaleTrace_GenOnAgreePf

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
theorem _root_.solution (y : PN k N) : ∃ i : Fin (N + 1), y ∈ Proj.basicOpen (homogeneousSubmodule (Fin (N + 1)) k) (X i) := by
  have htop := Proj.iSup_basicOpen_eq_top' (homogeneousSubmodule (Fin (N + 1)) k) (fun i : Fin (N + 1) => (X i : MvPolynomial (Fin (N + 1)) k))
    (fun i => ⟨1, (isHomogeneous_X k i)⟩) (by
      rw [eq_top_iff]
      rintro p -
      induction p using MvPolynomial.induction_on with
      | C c =>
        exact Subalgebra.algebraMap_mem _ (⟨C c, isHomogeneous_C _ c⟩ : homogeneousSubmodule (Fin (N + 1)) k 0)
      | add p q hp hq => exact add_mem hp hq
      | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩))
  have : y ∈ (⊤ : (PN k N).Opens) := trivial
  rw [← htop] at this
  exact TopologicalSpace.Opens.mem_iSup.1 this
end LateralTheory.EtaleTrace.Cov
