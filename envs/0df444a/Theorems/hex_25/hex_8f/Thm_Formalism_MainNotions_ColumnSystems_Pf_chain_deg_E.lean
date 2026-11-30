-- Prove2me | Theorems.hex_25.hex_8f.Thm_Formalism_MainNotions_ColumnSystems_Pf_chain_deg_E
-- name    : Formalism.MainNotions.ColumnSystems.Pf.chain_deg_E
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:19:56.923921+00:00
-- url     : https://prove2.me/theorems/258f5cec-3c61-44b0-b398-323ea909f4c6
-- title:
--   Pf: chain deg E
-- statement:
--   The Pf construction uses the chain deg E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentChainDegreeEven.lean#L71-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentChainDegreeEven.lean#L71-L79

import Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
variable {s r : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.chain_deg_E (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (b : SegBlock s r) (x : Fin (2 * s + 1)) (i : Fin s)
    (hx : x.val = 2 * i.val + 1) : (segChain p S aTop b).deg x =
      if i.val < S.sigma then coarseC p S aTop b i - b.sg i else coarseC p S aTop b i := by sorry
