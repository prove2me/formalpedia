-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.eq_on_unitary_of_toL2_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T14:34:09.718455+00:00
-- url     : https://prove2.me/submissions/02078927-7e1b-4045-963d-909763c7b8da

import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_31.hex_d9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SquareIntegrableInnerProduct
import Theorems.hex_ba.hex_2d.Thm_ReciprocityTheory_ChartRestriction_DS_exists_unitary_preimage
import Theorems.hex_ea.hex_15.Thm_ReciprocityTheory_ChartRestriction_DS_unitary_matrix_mem_set
import Theorems.hex_99.hex_1a.Thm_ReciprocityTheory_ChartRestriction_DS_continuous_unitary_matrix
import Theorems.hex_0f.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_toL2_eq_memLp_toLp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) {F G : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hFc : ContinuousOn F (UJset ε)) (hGc : ContinuousOn G (UJset ε))
    (hF : MemLp (fun g : Formalism.REAL.UJ ε => F (Formalism.MainNotions.S.umat g)) 2 (Formalism.REAL.muG ε))
    (hG : MemLp (fun g : Formalism.REAL.UJ ε => G (Formalism.MainNotions.S.umat g)) 2 (Formalism.REAL.muG ε))
    (h : toL2 ε F = toL2 ε G) : ∀ g ∈ UJset ε, F g = G g := by
  have h' := h
  rw [toL2_eq_memLp_toLp ε hF, toL2_eq_memLp_toLp ε hG] at h'
  have hae := (MemLp.toLp_eq_toLp_iff hF hG).mp h'
  have hcF : Continuous (fun g : Formalism.REAL.UJ ε => F (Formalism.MainNotions.S.umat g)) :=
    hFc.comp_continuous (continuous_unitary_matrix ε) (unitary_matrix_mem_set ε)
  have hcG : Continuous (fun g : Formalism.REAL.UJ ε => G (Formalism.MainNotions.S.umat g)) :=
    hGc.comp_continuous (continuous_unitary_matrix ε) (unitary_matrix_mem_set ε)
  haveI : MeasureTheory.Measure.IsOpenPosMeasure (Formalism.REAL.muG ε) := by
    first
    | infer_instance
    | (unfold Formalism.REAL.muG; infer_instance)
  have heq := (Continuous.ae_eq_iff_eq (Formalism.REAL.muG ε) hcF hcG).mp hae
  intro g hg
  obtain ⟨y, rfl⟩ := exists_unitary_preimage ε hg
  exact congrFun heq y
end ReciprocityTheory.ChartRestriction.DS
