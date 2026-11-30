-- Prove2me | Theorems.hex_0e.hex_ca.Thm_PIW_MassDataColumns_theta_eps_cases
-- name    : PIW.MassDataColumns.theta_eps_cases
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:05:27.452137+00:00
-- url     : https://prove2.me/theorems/0eca5eab-78ff-5de8-9c32-522ab0ab03c1
-- title:
--   Mass Data Columns: theta eps cases
-- statement:
--   The Mass Data Columns construction uses the theta eps cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/ThetaEpsCases.lean#L25-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/ThetaEpsCases.lean#L25-L47

import Definitions.hex_4b.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HModelAllOf
import Definitions.hex_b4.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImABwdEps
import Definitions.hex_8d.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ThetaEpsCases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {D : D7}

theorem PIW.MassDataColumns.theta_eps_cases (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
    (hθ : IsSplitEquiv X p θ) : θ (epsP X p) = (1, 0) ∨ θ (epsP X p) = (0, 1) := by sorry
