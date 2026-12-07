-- Prove2me | Theorems.hex_3f.hex_76.Thm_GlobalTheory_HSShort_SplitCoord_exists_eq_C_mul_prod
-- name    : GlobalTheory.HSShort.SplitCoord.exists_eq_C_mul_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:54:19.694882+00:00
-- url     : https://prove2.me/theorems/3f764926-2154-5e1f-94e9-217c5361d2a2
-- title:
--   Split Coord: exists eq C mul prod
-- statement:
--   The Split Coord construction uses the exists eq C mul prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoordinatesSpecialisedFormProdLinearForms.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoordinatesSpecialisedFormProdLinearForms.lean#L48-L56

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_51.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsCoordAtPoints
import Definitions.hex_c2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordinatesSpecialisedFormProdLinearForms
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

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
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
open GlobalTheory.HSShort GlobalTheory.HSChoice MvPolynomial
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.SplitCoord

theorem GlobalTheory.HSShort.SplitCoord.exists_eq_C_mul_prod {E K ι : Type} [Field E] [Field K] [Fintype ι] (φ : E →+* K) {N : ℕ}
    {Q : MvPolynomial (Fin 1 × Fin N) E} {y v : ι → Fin N → E} {z : ι → Fin N → K} {a : ι → E} (hy : ∀ p, y p ≠ 0)
    (ha : ∀ p, a p ≠ 0) (ea : ∀ p, y p = a p • v p) (hz : ∀ p, z p = fun j => φ (v p j)) {c : K} (hc : c ≠ 0)
    (h : map φ Q = C c * ∏ p, lin (z p)) : ∃ c₀ : E, c₀ ≠ 0 ∧ Q = C c₀ * ∏ p, lin (y p) := by sorry
