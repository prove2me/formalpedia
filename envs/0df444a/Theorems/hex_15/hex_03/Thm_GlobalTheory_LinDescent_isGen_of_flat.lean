-- Prove2me | Theorems.hex_15.hex_03.Thm_GlobalTheory_LinDescent_isGen_of_flat
-- name    : GlobalTheory.LinDescent.isGen_of_flat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:32:45.624176+00:00
-- url     : https://prove2.me/theorems/15033441-c184-51d4-8fec-454e5a40bda6
-- title:
--   Lin Descent: is Gen of flat
-- statement:
--   The Lin Descent construction uses the is Gen of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsDescentSymmetricLinearisedBundle.lean#L181-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsDescentSymmetricLinearisedBundle.lean#L181-L194

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_65.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentOfIsReduced
import Definitions.hex_5c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDescentSymmetricLinearisedBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LinDescent
open AlgebraicGeometry CategoryTheory Limits
open TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y : Scheme.{0}} {L : LB X} {C : Type} {t : C → (X ⟶ X)} {π : X ⟶ Y}

theorem GlobalTheory.LinDescent.isGen_of_flat [Flat π] [Surjective π] {Y' : Scheme.{0}} {M : LB Y} {N : LB Y'}
    {F : Y ⟶ Y'} (w : LB.Iso M (N.pull F))
    (h : ∀ (x : X) j j' k k', F (π x) ∈ N.U j → F (π x) ∈ N.U j' → π x ∈ M.U k → π x ∈ M.U k' →
      gw w (𝟙 X ≫ π) x j k = gm ((𝟙 X ≫ π) ≫ F) x _ (N.g j j') *
        (gm (𝟙 X ≫ π) x _ (M.g k k'))⁻¹ * gw w (𝟙 X ≫ π) x j' k') : w.IsGen := by sorry
