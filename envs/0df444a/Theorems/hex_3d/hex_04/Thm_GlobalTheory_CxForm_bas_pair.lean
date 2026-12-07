-- Prove2me | Theorems.hex_3d.hex_04.Thm_GlobalTheory_CxForm_bas_pair
-- name    : GlobalTheory.CxForm.bas_pair
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:21:22.584535+00:00
-- url     : https://prove2.me/theorems/3d04e386-4f36-56de-a875-dab6b80f4d70
-- title:
--   Cx Form: bas pair
-- statement:
--   The Cx Form construction uses the bas pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/CharChPartZero.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/CharChPartZero.lean#L28-L36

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

theorem GlobalTheory.CxForm.bas_pair (a b : Fin n) : bas n {a.castAdd n, b.natAdd n} = dz a * dzb b := by sorry
