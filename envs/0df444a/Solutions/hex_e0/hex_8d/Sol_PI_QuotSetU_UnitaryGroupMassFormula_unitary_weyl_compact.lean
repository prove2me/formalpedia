-- Prove2me | solution 1 for PI.QuotSetU.UnitaryGroupMassFormula.unitary_weyl_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:50:25.477911+00:00
-- url     : https://prove2.me/submissions/4d765427-e155-4b6c-8691-e435267a5710

import Definitions.hex_6e.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MulVecBvecApply
import Definitions.hex_bd.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MaximalCompactIsCompact
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Theorems.hex_50.hex_29.Thm_PI_QuotSetU_UnitaryGroupMassFormula_UWC_uw_entry_bound
import Theorems.hex_94.hex_8b.Thm_PI_QuotSetU_UnitaryGroupMassFormula_unitary_hermitian_group


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula.SW PI.QuotSetU.UnitaryGroupMassFormula.UWC
namespace PI.QuotSetU.UnitaryGroupMassFormula
theorem _root_.solution : UWCompact := by
  intro k r z hz hT
  have hcont : ∀ v : Fin (2 * r + k + 1) → ℂ,
      Continuous fun g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ => g *ᵥ v :=
    fun v => Continuous.matrix_mulVec continuous_id continuous_const
  have hcl : IsClosed (UWset k r z) := by
    have e : UWset k r z = UH (Hpk k r) ∩ ((⋂ a : Fin r,
        ({g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ | g *ᵥ bvec (eI k r a) = bvec (eI k r a)} ∩
          {g | g *ᵥ bvec (esI k r a) = bvec (esI k r a)})) ∩ {g | g *ᵥ z = z}) := by
      ext g
      simp only [UWset, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [e]
    refine (unitary_hermitian_group k r).1.inter (IsClosed.inter (isClosed_iInter fun a => ?_) ?_)
    · exact (isClosed_eq (hcont _) continuous_const).inter (isClosed_eq (hcont _) continuous_const)
    · exact isClosed_eq (hcont _) continuous_const
  have hB : IsCompact (Set.pi Set.univ fun _ : Fin (2 * r + k + 1) => Set.pi Set.univ fun _ : Fin (2 * r + k + 1) =>
      Metric.closedBall (0 : ℂ) (Bd k r z)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hB.of_isClosed_subset hcl ?_
  intro g hg i _ j _
  simpa using uw_entry_bound hz hT hg i j
end PI.QuotSetU.UnitaryGroupMassFormula
