-- Prove2me | Theorems.hex_2a.hex_78.Thm_LateralTheory_EtaleTrace_Cov_pn_irred
-- name    : LateralTheory.EtaleTrace.Cov.pn_irred
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:56.889131+00:00
-- url     : https://prove2.me/theorems/2a78f17e-85e0-579f-8d68-d96c7f8821c7
-- title:
--   Cov: pn irred
-- statement:
--   The Cov construction uses the pn irred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/PNIntegralPf.lean#L45-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/PNIntegralPf.lean#L45-L54

import Definitions.hex_01.hex_57.Def_Development_EtaleCohomology_EtaleTrace_PNBasicPf
import Definitions.hex_9c.hex_de.Def_Development_EtaleCohomology_EtaleTrace_PNIntegralPf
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

theorem LateralTheory.EtaleTrace.Cov.pn_irred (k : Type) [Field k] (d : ℕ) : IrreducibleSpace (PN k d) := by sorry
