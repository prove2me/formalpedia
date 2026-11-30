-- Prove2me | Theorems.hex_17.hex_ee.Thm_PI_MassDataKppVolLemmas_LocIdxLift_piV_ne
-- name    : PI.MassDataKppVolLemmas.LocIdxLift_piV_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:38:38.39471+00:00
-- url     : https://prove2.me/theorems/17ee1146-1ab3-5e44-a018-4b840eaf6ffa
-- title:
--   Mass Data Kpp Vol Lemmas: Loc Idx Lift pi V ne
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Loc Idx Lift pi V ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocIdxLift.lean#L134-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocIdxLift.lean#L134-L138

import Mathlib
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
import Definitions.hex_0c.hex_b3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BridgeFinK
import Definitions.hex_ca.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdxLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures Formalism.L2.SG.Sub NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)

theorem PI.MassDataKppVolLemmas.LocIdxLift_piV_ne (p v : HeightOneSpectrum (𝓞 I.F)) (h : v ≠ p) (y : HA (Fv I.F p) I.cm.sig I.J) :
    piV I v (liftHA I p y) = 1 := by sorry
