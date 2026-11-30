-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.int_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:58:18.266988+00:00
-- url     : https://prove2.me/submissions/95b6242d-502b-46f4-9c09-4c32f2773a35

import Mathlib
import Definitions.hex_00.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_EichESymmApply
import Definitions.hex_0e.hex_3e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocalTheoryWindows
import Definitions.hex_8d.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CommonMult
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution (D : Formalism.BasicNotions.D7) (s : Finset D.host.E) :
    ∃ n : ℤ, n ≠ 0 ∧ ∀ k ∈ s, ∃ o : 𝓞 D.host.E, algebraMap (𝓞 D.host.E) D.host.E o = (n : D.host.E) * k := by
  have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have := Algebra.IsAlgebraic.trans ℤ ℚ D.host.E
  obtain ⟨n, hn, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ s
  exact ⟨n, hn, fun k hk => ⟨⟨n • k, h k hk⟩, zsmul_eq_mul k n⟩⟩
end PI.UnitaryGroupMassFormula.CntFormula
