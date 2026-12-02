-- Prove2me | Theorems.hex_1d.hex_0c.Thm_LateralTheory_EtaleTrace_TwZero_of
-- name    : LateralTheory.EtaleTrace.TwZero_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:42:18.951245+00:00
-- url     : https://prove2.me/theorems/1d0c2baf-a758-5b78-881c-d5516215335f
-- title:
--   Etale Trace: Tw Zero of
-- statement:
--   The Etale Trace construction uses the Tw Zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TwZeroPf.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TwZeroPf.lean#L32-L33

import Definitions.hex_81.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_TwZeroPfGlue
import Definitions.hex_ae.hex_da.Def_Development_EtaleCohomology_EtaleTrace_TwZeroPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Opposite
open LateralTheory LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.TwZero_of (hTw : LateralTheory.EtaleFoundations.CongruenceLocalDecomposition.TwLoc) (hS : PrimSplit) (hL : SplitLoc) : TwZero := by sorry
