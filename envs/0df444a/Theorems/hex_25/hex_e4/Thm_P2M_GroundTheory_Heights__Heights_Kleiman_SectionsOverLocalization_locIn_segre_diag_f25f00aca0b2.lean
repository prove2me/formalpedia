-- Prove2me | Theorems.hex_25.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_segre_diag_f25f00aca0b2
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_segre_diag_f25f00aca0b2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:35:46.149639+00:00
-- url     : https://prove2.me/theorems/25e43c84-a6d6-59cd-b807-2cc214929105
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc In segre diag f25f00aca0b2: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc In segre diag f25f00ac
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc In segre diag f25f00aca0b2 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc In segre diag f25f00aca0b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreBase.lean#L220-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreBase.lean#L220-L235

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_segre_diag_f25f00aca0b2 [DecidableEq K] (d : ∀ k, ι k) (hd : segreVec y d ≠ 0)
    (p : Ideal (chartRingOver S (oneBlock (segreVec y)) (fun _ : Unit => d))) [p.IsPrime] :
    locIn (chartRingOver S (oneBlock (segreVec y)) (fun _ : Unit => d)) p =
      locIn (chartRingOver S (segreJoin y) (segreChart d d))
        (p.comap (Subalgebra.inclusion (segre_diag_le_block (S := S) y d hd))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«locIn_segre_diag» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_segre_diag_f25f00aca0b2
