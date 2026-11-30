-- Prove2me | Theorems.hex_15.hex_9f.Thm_Formalism_MainNotions_ColumnSystems_Pf_tau_rename
-- name    : Formalism.MainNotions.ColumnSystems.Pf.tau_rename
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:13:53.522832+00:00
-- url     : https://prove2.me/theorems/159f72cd-0b60-52eb-b32a-6f20c964febb
-- title:
--   Pf: tau rename
-- statement:
--   The Pf construction uses the tau rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/BlockInj.lean#L84-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/BlockInj.lean#L84-L90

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

theorem Formalism.MainNotions.ColumnSystems.Pf.tau_rename (y : MvPolynomial (Fin N × Fin r) (KK O)) :
    tau D (rename (chainEmb N r D.T.t) y) = rename (chainEmb N r D.T.t) y := by sorry
