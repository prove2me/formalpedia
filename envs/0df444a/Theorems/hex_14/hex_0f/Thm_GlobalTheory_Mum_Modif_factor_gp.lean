-- Prove2me | Theorems.hex_14.hex_0f.Thm_GlobalTheory_Mum_Modif_factor_gp
-- name    : GlobalTheory.Mum.Modif.factor_gp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T16:51:44.696776+00:00
-- url     : https://prove2.me/theorems/140f1e1c-f390-5282-9bd1-2ec6183cac1f
-- title:
--   Modif: factor gp
-- statement:
--   The Modif construction uses the factor gp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFactorFieldPointThroughGenericPoint.lean#L9-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFactorFieldPointThroughGenericPoint.lean#L9-L66

import Mathlib
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOne
import Definitions.hex_2f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorFieldPointThroughGenericPoint
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.Modif.factor_gp (R : Type) [CommRing R] [IsDomain R] (M : Modif R) (L : Type) [Field L] (ρ : R →+* L)
    (y : Sp L ⟶ M.S) (hρ : Function.Injective ρ) (hy : y ≫ M.π = spMap ρ) :
    ∃ ga : FractionRing R →+* L, (∀ r, ga (algebraMap R _ r) = ρ r) ∧ y = spMap ga ≫ M.gp := by sorry
