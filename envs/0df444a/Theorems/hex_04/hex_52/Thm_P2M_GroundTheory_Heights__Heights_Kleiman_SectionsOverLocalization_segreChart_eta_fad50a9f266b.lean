-- Prove2me | Theorems.hex_04.hex_52.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreChart_eta_fad50a9f266b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreChart_eta_fad50a9f266b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:24:38.589617+00:00
-- url     : https://prove2.me/theorems/04528aee-3f49-5623-a5e5-1d2cace3353e
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Chart eta fad50a9f266b: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Chart eta fad50a9f266b
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Chart eta fad50a9f266b construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Chart eta fad50a9f266b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreBase.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreBase.lean#L61-L65

import Mathlib
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (joinVec joinChart oneBlock pullDeg locIn modelPts)
open GroundTheory.Heights₂.Heights.NumbersDVR (segreVec)
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type}
  {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω)
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreChart_eta_fad50a9f266b (C : ∀ k, Sum.elim (fun _ : Unit => ∀ k, ι k) ι k) :
    ∃ d c, C = segreChart (ι := ι) d c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«segreChart_eta» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreChart_eta_fad50a9f266b
