-- Prove2me | Theorems.hex_31.hex_b4.Thm_GlobalTheory_CechPer_crystallineCechDeRhamComparison_bijective_complexAbelian
-- name    : GlobalTheory.CechPer.crystallineCechDeRhamComparison_bijective_complexAbelian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:01:28.378489+00:00
-- url     : https://prove2.me/theorems/31b4e7a8-2761-53e1-ac5a-8e28fa94b6a5
-- title:
--   Cech Per: crystalline Cech De Rham Comparison bijective complex Abelian
-- statement:
--   The Cech Per construction uses the crystalline Cech De Rham Comparison bijective complex Abelian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineCechDeRhamComparisonBijectiveComplexA.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineCechDeRhamComparisonBijectiveComplexA.lean#L13-L19

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_db.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineSmoothLiftOfRelations
import Definitions.hex_88.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCechDeRhamComparisonBijectiveComplexA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CechPer

theorem GlobalTheory.CechPer.crystallineCechDeRhamComparison_bijective_complexAbelian :
    ∀ (A : Over (Sp ℂ)) [GrpObj A], IsAbelianScheme A → Function.Bijective (cmp1 (str A)) := by sorry
