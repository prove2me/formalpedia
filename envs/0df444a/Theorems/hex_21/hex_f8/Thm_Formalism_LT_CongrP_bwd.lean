-- Prove2me | Theorems.hex_21.hex_f8.Thm_Formalism_LT_CongrP_bwd
-- name    : Formalism.LT.CongrP.bwd
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T09:04:13.916999+00:00
-- url     : https://prove2.me/theorems/21f807a5-f197-4581-b007-37152b43d61d
-- title:
--   Congr P: bwd
-- statement:
--   The Congr P construction uses the bwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TorsionNormIteration/InverseIntegralClasses/CoeffSubstAddCMulXPow.lean#L142-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TorsionNormIteration/InverseIntegralClasses/CoeffSubstAddCMulXPow.lean#L142-L197

import Definitions.hex_53.hex_1c.Def_Formalism_TorsionNormIteration_InvIntegralOfClass
import Definitions.hex_cf.hex_18.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_SigmaNormLeOne
import Definitions.hex_2e.hex_0c.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_CoeffSubstAddCMulXPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
universe u
open Formalism Formalism.LT Formalism.LT.CongrP
open Formalism.G
variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem Formalism.LT.CongrP.bwd (h5 : Formalism.LT.CoeffBound.{u}) (h6 : Formalism.LT.PowCongr.{u, 0}) [CharZero K]
    {p q : ℕ} {σ : K →+* K} (hS : FunctionalEquationSetting K p q σ) {f : PowerSeries K}
    (hf0 : constantCoeff f = 0) (hf1 : coeff 1 f = 1) (hfe : IsFunEqType p q σ f)
    {α β : PowerSeries K}
    (hα0 : constantCoeff α = 0) (hβ0 : constantCoeff β = 0) (hα : IntegralPS α)
    (hβ : IntegralPS β) {r : ℕ} (hr : 1 ≤ r)
    (hd : DivBy ((p : K) ^ r) (f.subst α - f.subst β)) :
    DivBy ((p : K) ^ r) (α - β) := by sorry
