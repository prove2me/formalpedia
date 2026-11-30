-- Prove2me | Theorems.hex_3b.hex_86.Thm_LateralTheory_E_NormPf_FFPf_ffAlg
-- name    : LateralTheory.E.NormPf.FFPf.ffAlg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:58:55.497365+00:00
-- url     : https://prove2.me/theorems/3b869ad6-2fda-54c2-b720-8c67e7c1ee57
-- title:
--   FFPf: ff Alg
-- statement:
--   The FFPf construction uses the ff Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralNormalization/AlgClosedOfAic.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralNormalization/AlgClosedOfAic.lean#L48-L54

import Definitions.hex_df.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization
import Definitions.hex_36.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_AlgClosedOfAic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.NormPf LateralTheory.E.NormPf.FFPf

theorem LateralTheory.E.NormPf.FFPf.ffAlg : FFAlg := by sorry
