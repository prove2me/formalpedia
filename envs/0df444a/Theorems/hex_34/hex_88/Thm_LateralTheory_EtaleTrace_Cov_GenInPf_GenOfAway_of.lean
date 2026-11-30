-- Prove2me | Theorems.hex_34.hex_88.Thm_LateralTheory_EtaleTrace_Cov_GenInPf_GenOfAway_of
-- name    : LateralTheory.EtaleTrace.Cov.GenInPf.GenOfAway_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:39:38.26537+00:00
-- url     : https://prove2.me/theorems/34887d69-b4d1-49c3-8e45-9981b7906fb0
-- title:
--   Gen In Pf: Gen Of Away of
-- statement:
--   The Gen In Pf construction uses the Gen Of Away of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOfAwayPf.lean#L104-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOfAwayPf.lean#L104-L128

import Definitions.hex_05.hex_2d.Def_Development_EtaleCohomology_EtaleTrace_GenInPf
import Definitions.hex_31.hex_79.Def_Development_EtaleCohomology_EtaleTrace_GenOfAwayPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov LateralTheory.EtaleTrace.Cov.GenInPf
variable {k : Type} [Field k] {N : ℕ}

theorem LateralTheory.EtaleTrace.Cov.GenInPf.GenOfAway_of : GenOfAway := by sorry
