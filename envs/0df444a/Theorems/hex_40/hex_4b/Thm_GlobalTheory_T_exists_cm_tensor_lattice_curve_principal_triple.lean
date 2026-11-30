-- Prove2me | Theorems.hex_40.hex_4b.Thm_GlobalTheory_T_exists_cm_tensor_lattice_curve_principal_triple
-- name    : GlobalTheory.T.exists_cm_tensor_lattice_curve_principal_triple
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:48:41.389755+00:00
-- url     : https://prove2.me/theorems/404b282b-3f88-4292-8d4e-37a4dc3ef07e
-- title:
--   T: exists cm tensor lattice curve principal triple
-- statement:
--   The T construction uses the exists cm tensor lattice curve principal triple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsCmTensorLatticeCurvePrincipalTripleStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsCmTensorLatticeCurvePrincipalTripleStatement.lean#L10-L11

import Mathlib
import Definitions.hex_23.hex_59.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmTensorLatticeCurvePrincipalTriple
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_97.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmTensorLatticeCurvePrincipalTripleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_cm_tensor_lattice_curve_principal_triple : Out.Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] [IsNoetherianRing R] (ω : R) (C : Ell H R ω) (D : Datum H) (ε : ℤˣ) (h : D.La → D.La → OK H), IsKForm D ε h → (∀ x : D.La, x ≠ 0 → 0 < (ε : ℤ) * D.EF (H.w0 • x) x) → ∃ T : PAT H (Sp R), Nonempty (IsTen C D h T) ∧ T.g = Module.finrank ℚ E / 2 * (D.p + D.q) := by sorry
