-- Prove2me | Theorems.hex_17.hex_e8.Thm_SquareStatements_emb_holoOn
-- name    : SquareStatements.emb_holoOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:07:50.66985+00:00
-- url     : https://prove2.me/theorems/17e89610-7d87-5e88-8588-4dac84f442f8
-- title:
--   Square Statements: emb holo On
-- statement:
--   The Square Statements construction uses the emb holo On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/EmbImmersion.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/EmbImmersion.lean#L12-L28

import Definitions.hex_5f.hex_4c.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_AntisymmetryFibreSquares
import Definitions.hex_08.hex_f8.Def_Development_WeilBound_CoreStatements_CentralCharts_PotLoc
import Definitions.hex_1f.hex_69.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_EmbImmersion
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SquareStatements
open MvPolynomial Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ)
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap)

theorem SquareStatements.emb_holoOn {e : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : FinHolAtlas e X)
    (B : FinHolAtlas e Y) (ψ : X → Y) (hψ : HoloMap A B ψ) (V : Set Y) (g : Y → ℂ) (hg : B.HoloOn V g) :
    A.HoloOn (ψ ⁻¹' V) (g ∘ ψ) := by sorry
