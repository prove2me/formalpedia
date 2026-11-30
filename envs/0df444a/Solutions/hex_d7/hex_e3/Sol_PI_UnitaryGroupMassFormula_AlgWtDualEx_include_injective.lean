-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.AlgWtDualEx.include_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:36:33.846928+00:00
-- url     : https://prove2.me/submissions/9229f5ab-6fd1-4729-93e6-8f5f213ba508

import Definitions.hex_84.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_Development
import Definitions.hex_0f.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_IncludeInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.AlgWtDualEx
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
local notation3 "L⁺" => NumberField.maximalRealSubfield L
namespace PI.UnitaryGroupMassFormula.AlgWtDualEx
theorem _root_.solution :
    Function.Injective (Algebra.TensorProduct.includeLeftRingHom : L →+* AL L) :=
  (Algebra.TensorProduct.includeLeftRingHom : L →+* AL L).injective
end PI.UnitaryGroupMassFormula.AlgWtDualEx
