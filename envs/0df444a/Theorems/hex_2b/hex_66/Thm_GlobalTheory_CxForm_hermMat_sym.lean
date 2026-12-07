-- Prove2me | Theorems.hex_2b.hex_66.Thm_GlobalTheory_CxForm_hermMat_sym
-- name    : GlobalTheory.CxForm.hermMat_sym
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:21:13.475426+00:00
-- url     : https://prove2.me/theorems/2b664144-1805-54f9-ad8a-54bf9ecfb0c4
-- title:
--   Cx Form: herm Mat sym
-- statement:
--   The Cx Form construction uses the herm Mat sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/CharChPartZero.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/CharChPartZero.lean#L38-L39

import Mathlib
import Definitions.hex_6c.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConstantOneMemNonvanishing_2c1d0ce2c167870e
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_16.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CharChPartZero_10787869fc9fde81
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Set Matrix MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CxForm
variable {n : ℕ}

theorem GlobalTheory.CxForm.hermMat_sym (a b : Fin n) : hermMat (Complex.I • (dz a * dzb b)) a b = 1 := by sorry
