-- Prove2me | solution 1 for GlobalTheory.LevelCompare.map_serSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:25:46.898654+00:00
-- url     : https://prove2.me/submissions/ea167d62-a758-40eb-8ca7-cbdabbb806f7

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
import Theorems.hex_59.hex_17.Thm_GlobalTheory_LevelCompare_serSpan_le
import Theorems.hex_49.hex_55.Thm_GlobalTheory_LevelCompare_isLaurent_twist
import Theorems.hex_25.hex_96.Thm_GlobalTheory_LevelCompare_twist_serMul
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist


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
theorem _root_.solution {c : L} (hc : c ≠ 0) (g : M →ₗ[L] M') (S : Set (ℤ → M)) (hS : ∀ y ∈ S, IsLaurent y) :
    (serSpan L S).map (twist c g) = serSpan L (twist c g '' S) := by
  apply le_antisymm
  · refine Submodule.map_le_iff_le_comap.2 (serSpan_le fun f u hu hl => ?_)
    exact Submodule.subset_span ⟨_, _, ⟨u, hu, rfl⟩, isLaurent_twist c g hl, twist_serMul hc g f hl⟩
  · refine serSpan_le ?_
    rintro f _ ⟨u, hu, rfl⟩ -
    refine ⟨serMul (rescale c⁻¹ f) u, Submodule.subset_span ⟨_, u, hu, hS u hu, rfl⟩, ?_⟩
    rw [twist_serMul hc g _ (hS u hu), rescale_rescale, inv_mul_cancel₀ hc, rescale_one, RingHom.id_apply]
end GlobalTheory.LevelCompare
