-- Prove2me | Theorems.hex_36.hex_af.Thm_LateralTheory_EtaleTrace_Cov_FinSurj_of_basic
-- name    : LateralTheory.EtaleTrace.Cov.FinSurj_of_basic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:54:07.677812+00:00
-- url     : https://prove2.me/theorems/36afc52d-9701-596b-89b0-a1c8ad61e32b
-- title:
--   Cov: Fin Surj of basic
-- statement:
--   The Cov construction uses the Fin Surj of basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FinSurjPfDense.lean#L51-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FinSurjPfDense.lean#L51-L51

import Definitions.hex_3c.hex_fe.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPf
import Definitions.hex_93.hex_72.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfDense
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

theorem LateralTheory.EtaleTrace.Cov.FinSurj_of_basic (h1 : PNBasic) (hA : FSAffine) : FinSurj := by sorry
