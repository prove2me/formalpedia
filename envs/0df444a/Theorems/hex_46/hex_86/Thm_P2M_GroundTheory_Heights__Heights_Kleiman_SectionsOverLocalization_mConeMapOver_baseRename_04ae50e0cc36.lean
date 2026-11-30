-- Prove2me | Theorems.hex_46.hex_86.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mConeMapOver_baseRename_04ae50e0cc36
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mConeMapOver_baseRename_04ae50e0cc36
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:36:12.236123+00:00
-- url     : https://prove2.me/theorems/46866d67-a013-5a62-b598-ae94b0650590
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Cone Map Over base Rename 04ae50e0cc36: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Cone Map Over
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Cone Map Over base Rename 04ae50e0cc36 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Cone Map Over base Rename 04ae50e0cc36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MConeMapOverBaseRename.lean#L64-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MConeMapOverBaseRename.lean#L64-L70

import Mathlib
import Definitions.hex_96.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PLineBundleRestrict
import Definitions.hex_d1.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeMIdealOverGraph
import Definitions.hex_fb.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MConeMapOverBaseRename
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver)
noncomputable section
universe u w
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {N m : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mConeMapOver_baseRename_04ae50e0cc36 (x : Fin (N + 1) → Ω) (s : Fin m → Ω) {g : Kleiman.Poly k N} {e : ℕ}
    (hg : g.IsHomogeneous e) :
    mConeMapOver k (graphVec x s) (baseRename g) = C (aeval x g) * X baseBlock ^ e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mConeMapOver_baseRename» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mConeMapOver_baseRename_04ae50e0cc36
