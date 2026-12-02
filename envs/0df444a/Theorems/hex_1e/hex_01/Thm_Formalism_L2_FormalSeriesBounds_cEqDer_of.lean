-- Prove2me | Theorems.hex_1e.hex_01.Thm_Formalism_L2_FormalSeriesBounds_cEqDer_of
-- name    : Formalism.L2.FormalSeriesBounds.cEqDer_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:30:26.820241+00:00
-- url     : https://prove2.me/theorems/1e016d7d-a932-5f87-bf0d-91df014217e4
-- title:
--   Formal Series Bounds: c Eq Der of
-- statement:
--   The Formal Series Bounds construction uses the c Eq Der of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqDer.lean#L165-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqDer.lean#L165-L230

import Definitions.hex_2d.hex_97.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqSum2
import Definitions.hex_6f.hex_30.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds PartialDerivEval RowTiePCEq ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C]
open RowTiePCEqDer

theorem Formalism.L2.FormalSeriesBounds.cEqDer_of
    (hE : ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (O : Type) [CommRing O] [StarRing O] (dd : ℕ)
      (Y : FBChart C V O dd), ExDerSt Y)
    (hM : ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (O : Type) [CommRing O] [StarRing O] (dd : ℕ)
      (Y : FBChart C V O dd), GermIIMSt Y) : CEqDerSt := by sorry
