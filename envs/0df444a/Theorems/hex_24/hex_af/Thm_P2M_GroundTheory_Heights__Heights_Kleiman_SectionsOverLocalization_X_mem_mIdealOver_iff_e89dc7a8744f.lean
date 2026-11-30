-- Prove2me | Theorems.hex_24.hex_af.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_X_mem_mIdealOver_iff_e89dc7a8744f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_X_mem_mIdealOver_iff_e89dc7a8744f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:21:17.949283+00:00
-- url     : https://prove2.me/theorems/24af600d-1746-515c-bfb0-1adb90537fa0
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization X mem m Ideal Over iff e89dc7a8744f: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization X mem m Ideal Over if
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization X mem m Ideal Over iff e89dc7a8744f construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization X mem m Ideal Over iff e89dc7a8744f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/XMemMIdealOverIff.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/XMemMIdealOverIff.lean#L22-L25

import Mathlib
import Definitions.hex_cc.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerLast
import Definitions.hex_69.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTail
import Definitions.hex_f9.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_InterNumRestrictSt
import Definitions.hex_49.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraLast
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_f9.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_XMemMIdealOverIff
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
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ a, Fintype (ι a)] {k : Type} [Field k]
omit [Fintype K] [DecidableEq K] [∀ a, Fintype (ι a)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_X_mem_mIdealOver_iff_e89dc7a8744f {Ω : Type} [Field Ω] [Algebra k Ω] (y : (Σ a, ι a) → Ω) (p : Σ a, ι a) :
    (X p : NumbersDVR.MRing ι k) ∈ mIdealOver k y ↔ y p = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«X_mem_mIdealOver_iff» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_X_mem_mIdealOver_iff_e89dc7a8744f
