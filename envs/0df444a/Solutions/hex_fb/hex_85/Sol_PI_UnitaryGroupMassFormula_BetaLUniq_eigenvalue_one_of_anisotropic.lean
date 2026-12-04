-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.eigenvalue_one_of_anisotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:41:59.774693+00:00
-- url     : https://prove2.me/submissions/9dae567d-ad9e-4138-b335-5b183c23cbef

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Definitions.hex_fc.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_WAniso
import Definitions.hex_b4.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_CMNorm
import Definitions.hex_1a.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EigenvalueLastLineOne
import Theorems.hex_7b.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_eigenOne_gen
import Theorems.hex_90.hex_25.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_gS_ge_three
import Theorems.hex_2e.hex_e0.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_cm_norm_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open PI.UnitaryGroupMassFormula.BetaLUniq.EigA PI.UnitaryGroupMassFormula.BetaLUniq.EigB
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.BetaLUniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.BetaLUniq
theorem _root_.solution (hW : WAniso) : EigenvalueLastLineOne := by
  intro D u u' Λ F F' F'' β₁ β₂ hF hT' hT'' _ _ hP1 hP2 _ _ v hv hvX _ μ hμ
  have hvv : (hS D).hT v v ≠ 0 := fun h => hvX (hW D u' F' v hv h)
  exact eigenOne_gen Λ β₁ β₂ (gS_ge_three D) (fun μ h φ => cm_norm_eq_one D μ h φ) hF.1 hF.2.1
    hF.2.2.2 hT'.2.1 hT''.2.1 hP1 hP2 v hv hvX hvv μ hμ
end PI.UnitaryGroupMassFormula.BetaLUniq
