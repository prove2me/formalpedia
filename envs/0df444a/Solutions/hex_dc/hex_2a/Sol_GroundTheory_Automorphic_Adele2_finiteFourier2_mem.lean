-- Prove2me | solution 1 for GroundTheory.Automorphic.Adele2.finiteFourier2_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:41:01.973592+00:00
-- url     : https://prove2.me/submissions/881efb51-e63e-4a92-9bbf-9a9065f5cd63

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_36.hex_e7.Def_GroundTheory_AutomorphicForms_GL2_ExistsForallAddEqOfMemFiniteSchwartzBruhat2
import Theorems.hex_19.hex_1a.Thm_GroundTheory_Automorphic_Adele2_finiteSchwartzBruhat2_eq_span
import Theorems.hex_10.hex_8a.Thm_GroundTheory_Automorphic_Adele2_integrable_of_mem_finiteSchwartzBruhat2
import Theorems.hex_20.hex_83.Thm_GroundTheory_Automorphic_Adele2_finiteFourier2_add
import Theorems.hex_63.hex_3b.Thm_GroundTheory_Automorphic_Adele2_finiteFourier2_smul
import Theorems.hex_50.hex_5c.Thm_GroundTheory_Automorphic_Adele2_finiteFourier2_zero
import Theorems.hex_3d.hex_47.Thm_GroundTheory_Automorphic_Adele2_finiteFourier2_finiteTensor2_mem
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
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing Matrix nonZeroDivisors Pointwise
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace GroundTheory.Automorphic.Adele2
theorem _root_.solution {f : (Fin 2 → 𝔸ᶠ[K]) → ℂ} (hf : f ∈ finiteSchwartzBruhat2 K) :
    finiteFourier2 K f ∈ finiteSchwartzBruhat2 K := by
  rw [finiteSchwartzBruhat2_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨⟨I, a⟩, rfl⟩ := hg
    exact finiteFourier2_finiteTensor2_mem fun i ↦ cosetIndicator_mem_finiteSchwartzBruhat I (a i)
  | zero => rw [finiteFourier2_zero]; exact zero_mem _
  | add g h hg hh ihg ihh =>
    rw [← finiteSchwartzBruhat2_eq_span] at hg hh
    rw [finiteFourier2_add (integrable_of_mem_finiteSchwartzBruhat2 hg)
      (integrable_of_mem_finiteSchwartzBruhat2 hh)]
    exact add_mem ihg ihh
  | smul c g _ ih =>
    rw [finiteFourier2_smul]
    exact Submodule.smul_mem _ c ih
end GroundTheory.Automorphic.Adele2
