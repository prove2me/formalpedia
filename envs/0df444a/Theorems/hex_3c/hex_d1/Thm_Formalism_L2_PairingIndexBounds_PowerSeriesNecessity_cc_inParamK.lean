-- Prove2me | Theorems.hex_3c.hex_d1.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_cc_inParamK
-- name    : Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.cc_inParamK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:28:57.56813+00:00
-- url     : https://prove2.me/theorems/3cd1fe82-69a2-5bc4-adc7-11b3469633fb
-- title:
--   Power Series Necessity: cc in Param K
-- statement:
--   The Power Series Necessity construction uses the cc in Param K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/CcMemOfK1loc.lean#L47-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/CcMemOfK1loc.lean#L47-L55

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_ca.hex_7a.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_CcMemOfK1loc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.cc_inParamK {ι : Type} [Finite ι] (K1 : Type) [Field K1] [Algebra (K0 p) K1] (f : MvPowerSeries ι K1) :
    MvPowerSeries.constantCoeff (inParamK p K1 f) = MvPowerSeries.constantCoeff f := by sorry
