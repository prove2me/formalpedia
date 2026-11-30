-- Prove2me | Theorems.hex_19.hex_4f.Thm_PositivityTheory_Xgf_discriminant_bound_sqrt_neg_prime
-- name    : PositivityTheory.Xgf.discriminant_bound_sqrt_neg_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:56:20.991211+00:00
-- url     : https://prove2.me/theorems/194f3541-8238-5673-bd6c-d2bd5c8c6463
-- title:
--   Xgf: discriminant bound sqrt neg prime
-- statement:
--   The Xgf construction uses the discriminant bound sqrt neg prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/SqrtDiscriminantBoundsCmField.lean#L41-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/SqrtDiscriminantBoundsCmField.lean#L41-L73

import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_fa.hex_74.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SqrtDiscriminantBoundsCmField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgf
variable {O J : Type} [CommRing O] [Fintype J] [DecidableEq J]

theorem PositivityTheory.Xgf.discriminant_bound_sqrt_neg_prime (b : Module.Basis J ℤ O) (d : ℕ) (hd : d.Prime) (r : O) (hr : r ^ 2 = -(d : O))
    (h0 : Algebra.discr ℤ b ≠ 0) : (d : ℤ) ^ Fintype.card J ≤ Algebra.discr ℤ b ^ 2 := by sorry
