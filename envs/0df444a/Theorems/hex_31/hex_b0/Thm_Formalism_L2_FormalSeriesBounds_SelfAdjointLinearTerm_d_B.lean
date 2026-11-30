-- Prove2me | Theorems.hex_31.hex_b0.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_d_B
-- name    : Formalism.L2.FormalSeriesBounds.SelfAdjointLinearTerm.d_B
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:34:52.461376+00:00
-- url     : https://prove2.me/theorems/31b0348d-2a1c-4499-889b-19c3ccf97287
-- title:
--   Self Adjoint Linear Term: d B
-- statement:
--   The Self Adjoint Linear Term construction uses the d B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroCompCoordinate.lean#L136-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroCompCoordinate.lean#L136-L145

import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartAdd
import Definitions.hex_bf.hex_a9.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroCompCoordinate
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism.L2.FormalSeriesBounds.SelfAdjointLinearTerm
open PartialDerivEval FirstUnitSeriesIntegrality MulLFrob LiftedCoordinateEvaluation MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.SelfAdjointLinearTerm.d_B (B : Pt C 1 dd) (j k : Fin dd) :
    pderiv C ((1 : Fin 2), j) (comp1 B (pt C (n := 2) dd 1) k) =
      ev ![pt C (n := 2) dd 1] (pderiv C ((0 : Fin 1), j) (B k)) := by sorry
