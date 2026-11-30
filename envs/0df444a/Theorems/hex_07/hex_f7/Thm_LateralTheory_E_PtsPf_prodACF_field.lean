-- Prove2me | Theorems.hex_07.hex_f7.Thm_LateralTheory_E_PtsPf_prodACF_field
-- name    : LateralTheory.E.PtsPf.prodACF_field
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:58:29.00468+00:00
-- url     : https://prove2.me/theorems/07f7e49e-f97f-54a0-a63f-903ce1080230
-- title:
--   Pts Pf: prod ACF field
-- statement:
--   The Pts Pf construction uses the prod ACF field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProdACFField.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProdACFField.lean#L10-L17

import Definitions.hex_58.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_BuildCut
import Definitions.hex_38.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ProdACFField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.BuildCut
open LateralTheory LateralTheory.E LateralTheory.E.PtsPf
attribute [local instance] PrimeSpectrum.isPrime

theorem LateralTheory.E.PtsPf.prodACF_field (K : Type) [Field K] [IsAlgClosed K] : ProdACF K := by sorry
