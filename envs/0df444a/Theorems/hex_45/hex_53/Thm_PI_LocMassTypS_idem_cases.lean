-- Prove2me | Theorems.hex_45.hex_53.Thm_PI_LocMassTypS_idem_cases
-- name    : PI.LocMassTypS.idem_cases
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:46:24.338222+00:00
-- url     : https://prove2.me/theorems/455346b9-1db2-5b39-bab4-7b0baaf1ba45
-- title:
--   Loc Mass Typ S: idem cases
-- statement:
--   The Loc Mass Typ S construction uses the idem cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/SplitA.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/SplitA.lean#L98-L102

import Definitions.hex_a9.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SatSplit
import Definitions.hex_34.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_UnitaryLocalMassIdentity
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_41.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain
open scoped TensorProduct
open PI.LocMassTypW
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {e : A}
variable [FiniteDimensional K A] (h2 : Module.finrank K A = 2) (he : e * e = e) (h0 : e ≠ 0)
  (h1 : e ≠ 1)

theorem PI.LocMassTypS.idem_cases {a : K} (h : a * a = a) : a = 0 ∨ a = 1 := by sorry
