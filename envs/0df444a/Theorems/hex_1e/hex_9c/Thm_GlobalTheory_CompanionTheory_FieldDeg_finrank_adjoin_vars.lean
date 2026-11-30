-- Prove2me | Theorems.hex_1e.hex_9c.Thm_GlobalTheory_CompanionTheory_FieldDeg_finrank_adjoin_vars
-- name    : GlobalTheory.CompanionTheory.FieldDeg.finrank_adjoin_vars
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:19:26.673732+00:00
-- url     : https://prove2.me/theorems/1e9cd730-1ec7-48ca-9b4e-978c25f8605a
-- title:
--   Field Deg: finrank adjoin vars
-- statement:
--   The Field Deg construction uses the finrank adjoin vars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FinrankAdjoinVarsField.lean#L64-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FinrankAdjoinVarsField.lean#L64-L70

import Mathlib
import Definitions.hex_f6.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_BasisExtend
import Definitions.hex_eb.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinrankAdjoinVarsField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FieldDeg
open ReciprocityTheory.ChartRestriction.G.T0.VariableBasisExtension

theorem GlobalTheory.CompanionTheory.FieldDeg.finrank_adjoin_vars : ∀ (Ω₀ Ω : Type) [Field Ω₀] [Field Ω] (fn : Ω₀ →+* Ω) (I : Type) (d : ℕ), 0 < d → (letI := fn.toAlgebra; Module.finrank Ω₀ Ω = d) → letI := ((algebraMap Ω (FractionRing (MvPolynomial I Ω))).comp fn).toAlgebra; Module.finrank (IntermediateField.adjoin Ω₀ (Set.range fun q : I => algebraMap (MvPolynomial I Ω) (FractionRing (MvPolynomial I Ω)) (MvPolynomial.X q))) (FractionRing (MvPolynomial I Ω)) = d := by sorry
