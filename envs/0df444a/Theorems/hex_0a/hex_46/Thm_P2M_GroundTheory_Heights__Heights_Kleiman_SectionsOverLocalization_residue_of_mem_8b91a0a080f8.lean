-- Prove2me | Theorems.hex_0a.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_residue_of_mem_8b91a0a080f8
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_residue_of_mem_8b91a0a080f8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:33:53.644134+00:00
-- url     : https://prove2.me/theorems/0a4642e4-0937-5cde-b9fc-060bb87d35c0
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization residue of mem 8b91a0a080f8: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization residue of mem 8b91a0a080f8
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization residue of mem 8b91a0a080f8 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization residue of mem 8b91a0a080f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CoeNeZeroOfNotMem.lean#L154-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CoeNeZeroOfNotMem.lean#L154-L156

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn)
noncomputable section
variable {S : Type*} [CommRing S] {Ω : Type*} [Field Ω] [Algebra S Ω] {K : Type} {ι : K → Type}
  (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [hp : p.IsPrime]
open IndefiniteRowSideFullHecke.Kleiman2 (ResField residue resImage)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_residue_of_mem_8b91a0a080f8 (a : chartRingOver S y c) : residue S y c p a = resq y c p a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«residue_of_mem» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_residue_of_mem_8b91a0a080f8
