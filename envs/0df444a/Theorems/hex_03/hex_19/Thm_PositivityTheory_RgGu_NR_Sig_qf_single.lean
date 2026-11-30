-- Prove2me | Theorems.hex_03.hex_19.Thm_PositivityTheory_RgGu_NR_Sig_qf_single
-- name    : PositivityTheory.RgGu.NR.Sig.qf_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:36:37.743226+00:00
-- url     : https://prove2.me/theorems/03196a45-067c-5b81-b3c8-7f7d4ded01c3
-- title:
--   Sig: qf single
-- statement:
--   The Sig construction uses the qf single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/PosMkIff.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/PosMkIff.lean#L24-L27

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_6f.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_PosMkIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Module
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR PositivityTheory.RgGu.NR.Sig

theorem PositivityTheory.RgGu.NR.Sig.qf_single {n : ℕ} (M : Fin n → Fin n → ℂ) (i j : Fin n) :
    qf M (Pi.single i 1) (Pi.single j 1) = M i j := by sorry
