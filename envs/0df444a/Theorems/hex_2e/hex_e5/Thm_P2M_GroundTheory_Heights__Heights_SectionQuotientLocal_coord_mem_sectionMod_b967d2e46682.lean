-- Prove2me | Theorems.hex_2e.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_SectionQuotientLocal_coord_mem_sectionMod_b967d2e46682
-- name    : P2M_GroundTheory_Heights__Heights_SectionQuotientLocal_coord_mem_sectionMod_b967d2e46682
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:35:34.612483+00:00
-- url     : https://prove2.me/theorems/2ee5eb1f-9fcd-5dcd-bb0b-d53af1534754
-- title:
--   P2 M Ground Theory Heights  Heights Section Quotient Local coord mem section Mod b967d2e46682: P2 M Ground Theory Heights  Heights Section Quotient Local coord mem section Mod b967d2e46682
-- statement:
--   The P2 M Ground Theory Heights  Heights Section Quotient Local coord mem section Mod b967d2e46682 construction uses the P2 M Ground Theory Heights  Heights Section Quotient Local coord mem section Mod b967d2e46682 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionQuotLocal.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionQuotLocal.lean#L16-L22

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_72.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSectionQuotFinite
import Definitions.hex_6e.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSectionQuotLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.SectionQuotientLocal
variable {T : Type} {K' : Type} [Field K'] (y : (Σ _ : Unit, T) → K')

theorem P2M_GroundTheory_Heights__Heights_SectionQuotientLocal_coord_mem_sectionMod_b967d2e46682 (t : T) : y ⟨(), t⟩ ∈ sectionMod y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionQuotientLocal».«coord_mem_sectionMod» := P2M_GroundTheory_Heights__Heights_SectionQuotientLocal_coord_mem_sectionMod_b967d2e46682
