-- Prove2me | Theorems.hex_3f.hex_89.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_supp_extC_278fec335950
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_supp_extC_278fec335950
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:31:38.844681+00:00
-- url     : https://prove2.me/theorems/3f89401a-0b7a-52d2-a203-9ecf087fe7ab
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract supp ext C 278fec335950: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract supp
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract supp ext C 278fec335950 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract supp ext C 278fec335950 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L694-L704
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L694-L704

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
import Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
noncomputable section
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω]
variable {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k}
variable (S : Type) [CommRing S] [Algebra S Ω]
omit [LinearOrder K] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_supp_extC_278fec335950 {m : ℕ} {G : (∀ k, Finset (ι k)) → Submodule S Ω} {s : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι m → Ω}
    (hs : s ∈ cellCOf S G m)
    (hbot : ∀ I : ∀ k, Finset (ι k), (∀ k, (I k).Nonempty) → ¬ CellMeets y I → G I = ⊥) :
    Supp y (extC m s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«supp_extC» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_supp_extC_278fec335950
