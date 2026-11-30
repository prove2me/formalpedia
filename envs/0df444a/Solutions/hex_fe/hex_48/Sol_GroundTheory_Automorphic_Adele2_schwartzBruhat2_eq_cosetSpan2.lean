-- Prove2me | solution 1 for GroundTheory.Automorphic.Adele2.schwartzBruhat2_eq_cosetSpan2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:41:05.228656+00:00
-- url     : https://prove2.me/submissions/d44841f3-df80-4603-8344-beba1e53acfc

import Mathlib
import Definitions.hex_01.hex_be.Def_GroundTheory_AutomorphicForms_GL2_SummableNormIffAndTsumEqCoset2
import Definitions.hex_36.hex_e7.Def_GroundTheory_AutomorphicForms_GL2_ExistsForallAddEqOfMemFiniteSchwartzBruhat2
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
import Theorems.hex_8c.hex_f3.Thm_GroundTheory_Automorphic_Adele2_schwartzBruhatTensor2_mem
import Theorems.hex_28.hex_1b.Thm_GroundTheory_Automorphic_Adele2_schwartzBruhatTensor2_add
import Theorems.hex_f1.hex_b6.Thm_GroundTheory_Automorphic_Adele2_schwartzBruhatTensor2_smul
import Theorems.hex_79.hex_db.Thm_GroundTheory_Automorphic_Adele2_schwartzBruhatTensor2_zero
import Theorems.hex_19.hex_1a.Thm_GroundTheory_Automorphic_Adele2_finiteSchwartzBruhat2_eq_span
import Theorems.hex_5f.hex_09.Thm_GroundTheory_Automorphic_Adele2_finiteTensor2_mem
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_a9.hex_48.Thm_GroundTheory_Global_cosetIndicator_mem_finiteSchwartzBruhat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open GroundTheory.Global NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Filter
  Matrix
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.Adele2
theorem _root_.solution : schwartzBruhat2 K = cosetSpan2 (K := K) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨φ, g, hg, rfl⟩
    rw [finiteSchwartzBruhat2_eq_span] at hg
    induction hg using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨⟨I, b⟩, rfl⟩ := hh
      exact Submodule.subset_span ⟨φ, I, b, rfl⟩
    | zero => rw [schwartzBruhatTensor2_zero]; exact zero_mem _
    | add g h _ _ ihg ihh => rw [schwartzBruhatTensor2_add]; exact add_mem ihg ihh
    | smul a g _ ih => rw [schwartzBruhatTensor2_smul]; exact Submodule.smul_mem _ a ih
  · rintro _ ⟨φ, I, b, rfl⟩
    exact schwartzBruhatTensor2_mem φ (finiteTensor2_mem fun i ↦ cosetIndicator_mem_finiteSchwartzBruhat I (b i))
end GroundTheory.Automorphic.Adele2
