-- Prove2me | solution 1 for GlobalTheory.JointHarm.exists_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:01:51.242777+00:00
-- url     : https://prove2.me/submissions/fc3ebd63-c9ea-458e-acf8-1e9c71104e71

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
namespace GlobalTheory.JointHarm
theorem _root_.solution {V H : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ι : V →ₗ[ℂ] H) (R : Submodule ℂ V) [FiniteDimensional ℂ R] (w : V) :
    ∃ u ∈ R, ∀ v ∈ R, inner ℂ (ι v) (ι (w - u)) = 0 := by
  obtain ⟨_, ⟨u, hu, rfl⟩, o, ho, e⟩ := Submodule.exists_add_mem_mem_orthogonal (K := R.map ι) (ι w)
  refine ⟨u, hu, fun v hv => ?_⟩
  rw [map_sub, e, add_sub_cancel_left]
  exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem hv) ho
end GlobalTheory.JointHarm
