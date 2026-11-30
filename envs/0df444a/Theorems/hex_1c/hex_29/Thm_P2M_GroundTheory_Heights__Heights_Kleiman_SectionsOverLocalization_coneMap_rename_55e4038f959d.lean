-- Prove2me | Theorems.hex_1c.hex_29.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_coneMap_rename_55e4038f959d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_coneMap_rename_55e4038f959d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:33:50.693509+00:00
-- url     : https://prove2.me/theorems/1c2902d7-7d9e-5cb4-a7fe-a90e8342c162
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cone Map rename 55e4038f959d: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cone Map rename 55e4038f959d
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cone Map rename 55e4038f959d construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cone Map rename 55e4038f959d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PReindexDim.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PReindexDim.lean#L10-L21

import Mathlib
import Definitions.hex_1b.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisAltTer
import Definitions.hex_78.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PReindexDim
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_coneMap_rename_55e4038f959d {F : Type} [Field F] {κ : Type} {Ω : Type} [Field Ω] [Algebra F Ω] (x' : κ → Ω) {N : ℕ}
    (e : κ ≃ Fin (N + 1)) (p : NumbersDVR.MRing (fun _ : Unit => κ) F) :
    uniqueAlgEquiv Ω Unit (mConeMapOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') p) =
      ReciprocityTheory.ChartRestriction.G.Geo.coneMap F (x' ∘ e.symm) (rename (fun v : Σ _ : Unit, κ => e v.2) p) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«coneMap_rename» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_coneMap_rename_55e4038f959d
