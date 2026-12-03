-- Prove2me | Theorems.hex_3f.hex_72.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqEx_constantCoeff_pderiv
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePCEqEx.constantCoeff_pderiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T03:55:42.961156+00:00
-- url     : https://prove2.me/theorems/3f72cebb-eb64-551b-913d-9071a91a74ca
-- title:
--   Row Tie PCEq Ex: constant Coeff pderiv
-- statement:
--   The Row Tie PCEq Ex construction uses the constant Coeff pderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqEx.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqEx.lean#L31-L34

import Definitions.hex_41.hex_c0.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqM2
import Definitions.hex_03.hex_9e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open PartialDerivEval RowTiePCEqM
open Formalism.L2.FormalSeriesBounds.RowTiePCEqEx
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.RowTiePCEqEx.constantCoeff_pderiv {σ : Type} (q : σ) (f : MvPowerSeries σ C) :
    constantCoeff (pderiv C q f) = coeff (Finsupp.single q 1) f := by sorry
