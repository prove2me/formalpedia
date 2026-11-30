-- Prove2me | Theorems.hex_47.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueGen_aeval_ratioMon_eb3afe1a6c86
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueGen_aeval_ratioMon_eb3afe1a6c86
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:13:38.959817+00:00
-- url     : https://prove2.me/theorems/47f1639f-41d7-5e2e-831e-14d7f092d83f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Residue Gen aeval ratio Mon eb3afe1a6c86: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Residue Gen aeva
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Residue Gen aeval ratio Mon eb3afe1a6c86 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Residue Gen aeval ratio Mon eb3afe1a6c86 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RatioMonHomog.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RatioMonHomog.lean#L31-L35

import Mathlib
import Definitions.hex_22.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestSide
import Definitions.hex_db.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistModNatMul
import Definitions.hex_56.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsMonomialNotMem
import Definitions.hex_05.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RatioMonHomog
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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver secOver)
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomog)
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueGen_aeval_ratioMon_eb3afe1a6c86 {L : Type} [Field L] [Algebra F L] (z : (Σ k, ι k) → L) (β : K → ℤ)
    (c d : ∀ k, ι k) :
    aeval z (ResidueGen.ratioMon (F := F) β c d) =
      ∏ k, (z ⟨k, d k⟩ ^ (β k).toNat * z ⟨k, c k⟩ ^ (-β k).toNat) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ResidueGen».«aeval_ratioMon» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueGen_aeval_ratioMon_eb3afe1a6c86
