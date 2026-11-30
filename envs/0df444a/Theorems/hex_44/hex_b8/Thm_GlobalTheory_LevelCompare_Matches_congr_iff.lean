-- Prove2me | Theorems.hex_44.hex_b8.Thm_GlobalTheory_LevelCompare_Matches_congr_iff
-- name    : GlobalTheory.LevelCompare.Matches.congr_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:55:28.239278+00:00
-- url     : https://prove2.me/theorems/44b81d8a-2da9-4f30-a6cc-d1cbd9878401
-- title:
--   Matches: congr iff
-- statement:
--   The Matches construction uses the congr iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SimilitudesCorrespond.lean#L308-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SimilitudesCorrespond.lean#L308-L312

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}

theorem GlobalTheory.LevelCompare.Matches.congr_iff {g : Sim D} {u : Lhat D ≃ₗ[Zhat] Lhat D} (h : Matches g u) {n : ℕ} (hn : 0 < n)
    {𝔞 : Ideal (𝓞 E)} (h𝔞 : (n : 𝓞 E) ∈ 𝔞) (a b : D.La) :
    u (1 ⊗ₜ a) - 1 ⊗ₜ b ∈ hatSub D 𝔞 ↔ g.f n a - b ∈ 𝔞 • (⊤ : Submodule (𝓞 E) D.La) := by sorry
