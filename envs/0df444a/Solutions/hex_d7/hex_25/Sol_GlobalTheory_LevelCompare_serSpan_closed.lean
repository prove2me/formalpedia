-- Prove2me | solution 1 for GlobalTheory.LevelCompare.serSpan_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:46:24.180863+00:00
-- url     : https://prove2.me/submissions/b579bf28-0790-4428-8764-2dce7be4bb88

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GradedSeries
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfSumSmul
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqOfApply
import Definitions.hex_79.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntitoneFiltrationExistsAdaptedLinearIndepSet
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Theorems.hex_e6.hex_53.Thm_GlobalTheory_LevelCompare_isLaurent_serMul
import Theorems.hex_7b.hex_63.Thm_GlobalTheory_LevelCompare_serMul_mul
import Theorems.hex_87.hex_c2.Thm_GlobalTheory_LevelCompare_serMul_add
import Theorems.hex_f8.hex_97.Thm_GlobalTheory_LevelCompare_isLaurent_add
import Theorems.hex_3d.hex_45.Thm_GlobalTheory_LevelCompare_serMul_zero
import Theorems.hex_31.hex_af.Thm_GlobalTheory_LevelCompare_serMul_C
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelCompare
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachTie GlobalTheory.SenLines
variable {L M M' M'' : Type} [Field L] [AddCommGroup M] [Module L M] [AddCommGroup M'] [Module L M']
  [AddCommGroup M''] [Module L M'']
namespace GlobalTheory.LevelCompare
theorem _root_.solution {S : Set (ℤ → M)} {y : ℤ → M} (hy : y ∈ serSpan L S) :
    IsLaurent y ∧ ∀ f : L⟦X⟧, serMul f y ∈ serSpan L S := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, u, hu, hl, rfl⟩ := hy
    exact ⟨isLaurent_serMul g hl, fun f => Submodule.subset_span ⟨f * g, u, hu, hl, (serMul_mul f g hl).symm⟩⟩
  | zero => exact ⟨⟨0, fun _ _ => rfl⟩, fun f => by rw [serMul_zero]; exact zero_mem _⟩
  | add y z _ _ hy hz =>
    exact ⟨isLaurent_add hy.1 hz.1, fun f => by rw [serMul_add f hy.1 hz.1]; exact add_mem (hy.2 f) (hz.2 f)⟩
  | smul c y _ hy =>
    rw [← serMul_C]
    exact ⟨isLaurent_serMul _ hy.1, fun f => by rw [← serMul_mul _ _ hy.1]; exact hy.2 _⟩
end GlobalTheory.LevelCompare
