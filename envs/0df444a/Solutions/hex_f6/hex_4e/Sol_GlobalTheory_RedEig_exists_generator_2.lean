-- Prove2me | solution 2 for GlobalTheory.RedEig.exists_generator
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:26:05.431663+00:00
-- url     : https://prove2.me/submissions/64a52c34-6af1-41cc-9a83-6802c75d9dd7

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_f7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenspaceRankOneSpanStatement
import Definitions.hex_c6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RTensorResidueNonzeroOfSplitStatement
import Definitions.hex_41.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankEigenspaceEmbeddingOneStatement
import Definitions.hex_47.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRTensorRangeTensorAction
import Theorems.hex_96.hex_2a.Thm_GlobalTheory_CMCurveCompare_exists_generator
import Theorems.hex_43.hex_4e.Thm_GlobalTheory_HTLat_exists_generator
import Theorems.hex_53.hex_fe.Thm_GlobalTheory_IndivisibleSection_exists_generator
import Theorems.hex_cd.hex_fc.Thm_GlobalTheory_KeyOnPol_exists_generator
import Theorems.hex_d6.hex_dd.Thm_GlobalTheory_SelfDualGenus_exists_generator
import Theorems.hex_3a.hex_3e.Thm_GlobalTheory_TameKummer_exists_generator
import Theorems.hex_36.hex_ef.Thm_GlobalTheory_ThetaLocal_exists_generator
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open scoped TensorProduct
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.TotalFrame
open GlobalTheory GlobalTheory.RedEig
theorem _root_.solution {V M : Type} [CommRing V] [Nontrivial V] [AddCommGroup M] [Module V M] (P : Submodule V M)
    [Module.Free V P] [Module.Finite V P] (h1 : Module.finrank V P = 1) {Q : Submodule V M} (hQ : IsCompl P Q) :
    ∃ e ∈ P, P ≤ Submodule.span V {e} ∧ ∃ f : M →ₗ[V] V, f e = 1 := by
  let b := Module.finBasisOfFinrankEq V P h1
  refine ⟨(b 0 : M), (b 0).2, ?_, (b.coord 0).comp (Submodule.linearProjOfIsCompl P Q hQ), ?_⟩
  · intro x hx
    rw [Submodule.mem_span_singleton]
    refine ⟨b.repr ⟨x, hx⟩ 0, ?_⟩
    have := b.sum_repr ⟨x, hx⟩
    rw [Fin.sum_univ_one] at this
    simpa using congrArg Subtype.val this
  · show b.coord 0 (Submodule.linearProjOfIsCompl P Q hQ ((b 0 : P) : M)) = 1
    have hp : Submodule.linearProjOfIsCompl P Q hQ ((b 0 : P) : M) = b 0 :=
      Submodule.linearProjOfIsCompl_apply_left hQ (b 0)
    rw [hp]
    simp
