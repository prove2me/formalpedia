-- Prove2me | Theorems.hex_24.hex_76.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_adjoin_base_le_eecea6151c0d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_adjoin_base_le_eecea6151c0d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:33:53.800226+00:00
-- url     : https://prove2.me/theorems/24760508-b242-5d24-aded-bc04d743f9e7
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization adjoin base le eecea6151c0d: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization adjoin base le eecea6151c0d
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization adjoin base le eecea6151c0d construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization adjoin base le eecea6151c0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ZpowMemSubringOfInvMem.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ZpowMemSubringOfInvMem.lean#L47-L52

import Mathlib
import Definitions.hex_72.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisExtra
import Definitions.hex_de.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqAlt
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_49.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistBundleToSubSystem
import Definitions.hex_7e.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubringOfInvMem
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω]
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
omit [Fintype K] [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_adjoin_base_le_eecea6151c0d (y : (Σ k, ι k) → Ω) (k₀ : K) (c : ∀ k, ι k) :
    Algebra.adjoin F (Set.range fun i => IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ i / IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ (c k₀)) ≤
      chartRingOver F y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«adjoin_base_le» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_adjoin_base_le_eecea6151c0d
