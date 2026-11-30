-- Prove2me | Theorems.hex_19.hex_96.Thm_Formalism_MainNotions_ColumnSystems_Pf_ppi_rename
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ppi_rename
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:13:28.591134+00:00
-- url     : https://prove2.me/theorems/1996d3b4-2bb3-5ceb-a73a-b29d8e91fc99
-- title:
--   Pf: ppi rename
-- statement:
--   The Pf construction uses the ppi rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/BlockInj.lean#L122-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/BlockInj.lean#L122-L130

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

theorem Formalism.MainNotions.ColumnSystems.Pf.ppi_rename (y : MvPolynomial (Fin N × Fin r) (KK O)) : ppi D (rename (chainEmb N r D.T.t) y) = C y := by sorry
