-- Prove2me | Theorems.hex_17.hex_04.Thm_GlobalTheory_CompRat_exists_splitLat_of_signature
-- name    : GlobalTheory.CompRat.exists_splitLat_of_signature
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T17:48:27.029304+00:00
-- url     : https://prove2.me/theorems/1704f353-983b-56cd-aa5a-4a11ed3d3893
-- title:
--   Comp Rat: exists split Lat of signature
-- statement:
--   The Comp Rat construction uses the exists split Lat of signature property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsSplitLatticeDatumEverySignature.lean#L84-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsSplitLatticeDatumEverySignature.lean#L84-L95

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_2d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDatumSumAndAllSignatures
import Definitions.hex_8c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjDatum
import Definitions.hex_be.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianLatticeSignatureSplitOfDefiniteStatement
import Definitions.hex_74.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitLatticeDatumEverySignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.CompRat

theorem GlobalTheory.CompRat.exists_splitLat_of_signature : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (p q : ℕ), (∃ D₁ : Datum H, D₁.p = 1 ∧ D₁.q = 0) → ∃ D₀ : Datum H, D₀.p = p ∧ D₀.q = q ∧ SplitLat D₀ := by sorry
