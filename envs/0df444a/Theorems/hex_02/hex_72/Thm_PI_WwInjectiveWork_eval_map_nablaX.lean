-- Prove2me | Theorems.hex_02.hex_72.Thm_PI_WwInjectiveWork_eval_map_nablaX
-- name    : PI.WwInjectiveWork.eval_map_nablaX
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T08:45:55.632563+00:00
-- url     : https://prove2.me/theorems/027285f9-b665-51e7-a85d-f890b3aa1517
-- title:
--   Ww Injective Work: eval map nabla X
-- statement:
--   The Ww Injective Work construction uses the eval map nabla X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramInjectivity/InstFintypeColChoice.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramInjectivity/InstFintypeColChoice.lean#L17-L26

import Mathlib
import Definitions.hex_9a.hex_f0.Def_Formalism_PeriodIntegrals_WwInjective
import Definitions.hex_03.hex_91.Def_Formalism_PeriodIntegrals_WwCauchyBinet
import Definitions.hex_cc.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramInjectivity_GramVanish
import Definitions.hex_f7.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramInjectivity_InstFintypeColChoice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WwInjectiveWork
open MvPolynomial PI.WwInjective PI.WwInjective.KM
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] (N : ℕ) (nu : Lt → YoungDiagram)

theorem PI.WwInjectiveWork.eval_map_nablaX {K : Type} [CommRing K] (J : ColChoice N nu)
    (pt : Lt × ℕ × Fin N → K) :
    eval pt (map (Int.castRingHom K) (nablaX N nu J)) = minY N nu J (fun s a i => pt (s, i, a)) := by sorry
