-- Prove2me | solution 1 for GlobalTheory.PMon.Extract.exists_matrix_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:32:12.071792+00:00
-- url     : https://prove2.me/submissions/8c72fd97-eea0-4d6a-a784-02752eef1bfc

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_29.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDetResMat
import Definitions.hex_ea.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusFixedMatrixUnitsOfLatticeBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.PMon.ResR TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Extract
namespace GlobalTheory.PMon.Extract
theorem _root_.solution {F B n N : Type} [Field F] [CommRing B] [Algebra F B] [Fintype N]
    (u v : N → n → B) (h : Submodule.span F (Set.range u) ≤ Submodule.span F (Set.range v)) :
    ∃ G : Matrix N N F, ∀ (ψ : B →ₐ[F] B) (c : N) (i : n),
      ψ (u c i) = ∑ e, ψ (v e i) * algebraMap F B (G e c) := by
  classical
  have hc : ∀ c, ∃ g : N → F, ∑ e, g e • v e = u c := fun c =>
    (Submodule.mem_span_range_iff_exists_fun F).mp (h (Submodule.subset_span ⟨c, rfl⟩))
  choose g hg using hc
  refine ⟨Matrix.of fun e c => g c e, ?_⟩
  intro ψ c i
  rw [← hg c, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Pi.smul_apply, map_smul, Algebra.smul_def, mul_comm, Matrix.of_apply]
end GlobalTheory.PMon.Extract
