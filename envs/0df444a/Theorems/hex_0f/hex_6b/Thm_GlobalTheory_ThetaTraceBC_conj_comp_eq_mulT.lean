-- Prove2me | Theorems.hex_0f.hex_6b.Thm_GlobalTheory_ThetaTraceBC_conj_comp_eq_mulT
-- name    : GlobalTheory.ThetaTraceBC.conj_comp_eq_mulT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:44:22.578351+00:00
-- url     : https://prove2.me/theorems/0f6b91a1-db90-58b2-843e-53ec1b2e654b
-- title:
--   Theta Trace BC: conj comp eq mul T
-- statement:
--   The Theta Trace BC construction uses the conj comp eq mul T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsThetaTraceBaseChangeIff.lean#L218-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsThetaTraceBaseChangeIff.lean#L218-L235

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_52.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaTraceBaseChangeIff
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.ThetaTraceBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}

theorem GlobalTheory.ThetaTraceBC.conj_comp_eq_mulT {K : Type} [CommRing K] {x x' : Sp K ⟶ Xo.X} {f : Fib Xo x ⟶ Fib Xo x'}
    {f' : Fib Xo x' ⟶ Fib Xo x} {n : ℕ} (h : f ≫ f' = 𝟙 _ ^ n) :
    conj x x' f.left ≫ conj x' x f'.left = (mulT Xo.univ.t.G (Over.mk x) n).left := by sorry
