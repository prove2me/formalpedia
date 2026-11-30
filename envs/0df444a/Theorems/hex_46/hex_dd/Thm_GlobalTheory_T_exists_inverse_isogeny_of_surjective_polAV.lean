-- Prove2me | Theorems.hex_46.hex_dd.Thm_GlobalTheory_T_exists_inverse_isogeny_of_surjective_polAV
-- name    : GlobalTheory.T.exists_inverse_isogeny_of_surjective_polAV
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:29:55.221607+00:00
-- url     : https://prove2.me/theorems/46dd7d06-b1d5-519a-a3be-107aa1f51776
-- title:
--   T: exists inverse isogeny of surjective pol AV
-- statement:
--   The T construction uses the exists inverse isogeny of surjective pol AV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsInverseIsogenyPolAVStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsInverseIsogenyPolAVStatement.lean#L12-L13

import Mathlib
import Definitions.hex_47.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsInverseIsogenyPolAV
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_50.hex_87.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsInverseIsogenyPolAVStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_inverse_isogeny_of_surjective_polAV : ThetaUnifAV → Out.Laws → ∀ (K : Type) [Field K] (σ : K →+* ℂ) (P P' : Out.PolAV (Sp K)) (Φ : P.A ⟶ P'.A), P.g = P'.g → IsMonHom Φ → Surjective Φ.left → ∃ (N : ℕ) (ψ : P'.A ⟶ P.A), 0 < N ∧ IsMonHom ψ ∧ Φ ≫ ψ = 𝟙 P.A ^ N ∧ ψ ≫ Φ = 𝟙 P'.A ^ N := by sorry
