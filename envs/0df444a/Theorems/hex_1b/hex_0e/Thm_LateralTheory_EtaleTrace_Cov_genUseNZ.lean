-- Prove2me | Theorems.hex_1b.hex_0e.Thm_LateralTheory_EtaleTrace_Cov_genUseNZ
-- name    : LateralTheory.EtaleTrace.Cov.genUseNZ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:30:43.839593+00:00
-- url     : https://prove2.me/theorems/1b0ea9dc-de53-5c9d-82a8-fbe67d1ed9ac
-- title:
--   Cov: gen Use NZ
-- statement:
--   The Cov construction uses the gen Use NZ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenUsePf.lean#L67-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenUsePf.lean#L67-L86

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_c8.hex_0d.Def_Development_EtaleCohomology_EtaleTrace_GenUsePf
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

theorem LateralTheory.EtaleTrace.Cov.genUseNZ : GenUseNZ := by sorry
