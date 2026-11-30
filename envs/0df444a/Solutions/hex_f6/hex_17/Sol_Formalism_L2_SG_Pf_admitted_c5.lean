-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.c5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:09:37.437344+00:00
-- url     : https://prove2.me/submissions/40103646-d48f-4103-bec5-020820b8927c

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_60.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_OneParamHasDerivAt
import Theorems.hex_0b.hex_7b.Thm_Formalism_L2_SG_Pf_admitted_SkewDerivative_bound_one
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
namespace Formalism.L2.SG.Pf.admitted
theorem _root_.solution : CompactDerivativesBounded := by
  intro n ε H _ _ _ σ hσ S hfd hst
  have hb : ∀ p : Fin n × Fin n, ε p.1 = ε p.2 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ v ∈ isoK ε σ S, ‖dS σ (gen ε p) v‖ ≤ C * ‖v‖ :=
    fun p hp => SkewDerivative.bound_one σ hσ p hp S hfd hst
  choose! C hC0 hC using hb
  refine ⟨∑ q, max (C q) 0, fun p hp v hv => (hC p hp v hv).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))⟩
  exact (le_max_left _ _).trans
    (Finset.single_le_sum (f := fun q => max (C q) 0) (fun q _ => le_max_right _ _) (Finset.mem_univ p))
end Formalism.L2.SG.Pf.admitted
