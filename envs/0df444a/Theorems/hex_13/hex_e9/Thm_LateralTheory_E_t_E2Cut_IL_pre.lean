-- Prove2me | Theorems.hex_13.hex_e9.Thm_LateralTheory_E_t_E2Cut_IL_pre
-- name    : LateralTheory.E.t_E2Cut.IL.pre
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:42:52.424828+00:00
-- url     : https://prove2.me/theorems/13e98831-38c5-5bbc-a69a-ec1a3a8caf6b
-- title:
--   IL: pre
-- statement:
--   The IL construction uses the pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L131-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L131-L133

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E2Cut

theorem LateralTheory.E.t_E2Cut.IL.pre {W Z S : Scheme.{0}} {c : Z ⟶ S} (h : IL c) (v : W ⟶ Z) (hv : IsIntegralHom v) : IL (v ≫ c) := by sorry
