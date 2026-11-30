-- Prove2me | Theorems.hex_15.hex_c6.Thm_MassDataMassesW_massDataMasses_of_strongApprox
-- name    : MassDataMassesW.massDataMasses_of_strongApprox
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:54:50.465142+00:00
-- url     : https://prove2.me/theorems/15c603b2-b0d5-5ce0-9b8b-aaf2ffbfc01d
-- title:
--   Mass Data Masses W: mass Data Masses of strong Approx
-- statement:
--   The Mass Data Masses W construction uses the mass Data Masses of strong Approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/Assembly.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/Assembly.lean#L9-L15

import Definitions.hex_e5.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MassDataMassesOf
import Definitions.hex_1b.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MassHNonneg
import Definitions.hex_45.hex_1c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_EllipticCentralizerQuotientCompact
import Definitions.hex_3d.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_Assembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG.TypedSets
open MassDataMassesW

theorem MassDataMassesW.massDataMasses_of_strongApprox (hH : HinfCompact) (hK : KCompactOpen) (hC : ClassFinite) (hSA : StrongApproxN)
    (h3 : UnipotentFundamentalDomain) :
    ∀ {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I)
      (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf) (u u' : D.what₂.Word)
      (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E) (L : Formalism.L2.SG.TypedSets.LocIn (Formalism.L2.SG.TypedSets.TypX X))
      (A : Formalism.L2.SG.TypedSets.AnIn), Formalism.L2.SG.TypedSets.InMassesAt X hb hK FdN FdN' u u' X0 L A := by sorry
