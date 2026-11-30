-- Prove2me | Theorems.hex_3a.hex_71.Thm_LateralTheory_EtaleTrace_Cov_genUseRangeOf_of
-- name    : LateralTheory.EtaleTrace.Cov.genUseRangeOf_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:31:21.283574+00:00
-- url     : https://prove2.me/theorems/3a716fda-fec1-59fa-bb1d-acfc9aff0a4a
-- title:
--   Cov: gen Use Range Of of
-- statement:
--   The Cov construction uses the gen Use Range Of of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenUsePf.lean#L88-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenUsePf.lean#L88-L97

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

theorem LateralTheory.EtaleTrace.Cov.genUseRangeOf_of (hZ : GenUseNZ) : GenUseRangeOf := by sorry
