-- Prove2me | Theorems.hex_03.hex_28.Thm_LateralTheory_EtaleTrace_Cov_FinSurj_of
-- name    : LateralTheory.EtaleTrace.Cov.FinSurj_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:09:55.676795+00:00
-- url     : https://prove2.me/theorems/0328a865-b3c6-4836-ae0d-1e9d2a7ca477
-- title:
--   Cov: Fin Surj of
-- statement:
--   The Cov construction uses the Fin Surj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FinSurjPf.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FinSurjPf.lean#L21-L29

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_3c.hex_fe.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPf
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

theorem LateralTheory.EtaleTrace.Cov.FinSurj_of (h1 : PNBasic) (hA : FSAffine) (hD : FSDense) : FinSurj := by sorry
