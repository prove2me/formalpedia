-- Prove2me | Theorems.hex_1a.hex_42.Thm_LateralTheory_EtaleTrace_Cov_GenOut_of
-- name    : LateralTheory.EtaleTrace.Cov.GenOut_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:31:23.762447+00:00
-- url     : https://prove2.me/theorems/1a42bc0a-c72d-572f-b0ee-542ffbd96db6
-- title:
--   Cov: Gen Out of
-- statement:
--   The Cov construction uses the Gen Out of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOutPf.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOutPf.lean#L31-L33

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_19.hex_06.Def_Development_EtaleCohomology_EtaleTrace_GenOutPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov

theorem LateralTheory.EtaleTrace.Cov.GenOut_of (h1 : GenOutChart) (h2 : GenOutGlue) : GenOut := by sorry
