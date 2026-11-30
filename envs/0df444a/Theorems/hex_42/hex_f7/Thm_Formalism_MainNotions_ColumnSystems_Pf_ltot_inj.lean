-- Prove2me | Theorems.hex_42.hex_f7.Thm_Formalism_MainNotions_ColumnSystems_Pf_ltot_inj
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ltot_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:07:03.919504+00:00
-- url     : https://prove2.me/theorems/42f70dcc-4f3a-5eb5-aa21-3be0cbd6805f
-- title:
--   Pf: ltot inj
-- statement:
--   The Pf construction uses the ltot inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/BlockInj.lean#L163-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/BlockInj.lean#L163-L186

import Definitions.hex_e6.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockRank
import Definitions.hex_b4.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r] (D : BlockData N)

theorem Formalism.MainNotions.ColumnSystems.Pf.ltot_inj : Function.Injective (Ltot (O := O) (r := r) D) := by sorry
