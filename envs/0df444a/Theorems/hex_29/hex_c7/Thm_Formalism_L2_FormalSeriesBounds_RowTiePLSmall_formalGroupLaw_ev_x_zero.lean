-- Prove2me | Theorems.hex_29.hex_c7.Thm_Formalism_L2_FormalSeriesBounds_RowTiePLSmall_formalGroupLaw_ev_x_zero
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePLSmall.formalGroupLaw_ev_x_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:36:47.519784+00:00
-- url     : https://prove2.me/theorems/29c79b3a-bc8e-5a62-8f59-be343ae46602
-- title:
--   Row Tie PLSmall: formal Group Law ev x zero
-- statement:
--   The Row Tie PLSmall construction uses the formal Group Law ev x zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLSmall.lean#L33-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLSmall.lean#L33-L55

import Definitions.hex_a6.hex_bb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmallCv
import Definitions.hex_fd.hex_db.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmall
import Theorems.hex_3a.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_ev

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
open Formalism.L2.FormalSeriesBounds.RowTiePLSmall
open PartialDerivEval RowTiePE0 RowTiePProj
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.RowTiePLSmall.formalGroupLaw_ev_x_zero (Y : FBChart C V O dd) {n : ℕ} (A : Pt C n dd) (hA : ∀ j, constantCoeff (A j) = 0) (i : Fin dd) :
    ev (![A, 0] : Fin 2 → Pt C n dd) (Y.B.G.F i) = A i := by sorry
