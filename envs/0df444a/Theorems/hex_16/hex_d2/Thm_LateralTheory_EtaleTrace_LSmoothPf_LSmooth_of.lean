-- Prove2me | Theorems.hex_16.hex_d2.Thm_LateralTheory_EtaleTrace_LSmoothPf_LSmooth_of
-- name    : LateralTheory.EtaleTrace.LSmoothPf.LSmooth_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:41:17.830606+00:00
-- url     : https://prove2.me/theorems/16d29998-599d-5559-aa84-204221af442a
-- title:
--   LSmooth Pf: LSmooth of
-- statement:
--   The LSmooth Pf construction uses the LSmooth of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LSmoothPf.lean#L53-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LSmoothPf.lean#L53-L70

import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
import Definitions.hex_26.hex_c5.Def_Development_EtaleCohomology_EtaleTrace_LSmoothPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LSmoothPf
open CategoryTheory AlgebraicGeometry LateralTheory.EtaleTrace.LPdCut
attribute [local instance] MvPolynomial.gradedAlgebra

theorem LateralTheory.EtaleTrace.LSmoothPf.LSmooth_of (hC : LChart) : LSmooth := by sorry
