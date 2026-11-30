-- Prove2me | Theorems.hex_39.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SectionMapInj_exists_finset_span_3a1fef298c56
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SectionMapInj_exists_finset_span_3a1fef298c56
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:34:19.896574+00:00
-- url     : https://prove2.me/theorems/39ab1068-e4fd-5aa0-9cb4-4f9b9518c10c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Section Map Inj exists finset span 3a1fef298c56: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Section M
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Section Map Inj exists finset span 3a1fef298c56 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Section Map Inj exists finset span 3a1fef298c56 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowSmulEqZero.lean#L90-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowSmulEqZero.lean#L90-L102

import Mathlib
import Definitions.hex_5b.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideFurther
import Definitions.hex_98.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowSmulEqZero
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell cellMon IsMGraded)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SectionMapInj
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M]
variable [Module S M] [IsScalarTower S (MRingOver S ι) M]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SectionMapInj_exists_finset_span_3a1fef298c56 [IsNoetherian (MRingOver S ι) M] (𝓜 : (K → ℤ) → Submodule S M) :
    ∃ F : Finset M, (↑F : Set M) ⊆ killedSet (ι := ι) 𝓜 ∧
      ∀ y ∈ killedSet (ι := ι) 𝓜, y ∈ Submodule.span (MRingOver S ι) (↑F : Set M) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SectionMapInj».«exists_finset_span» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SectionMapInj_exists_finset_span_3a1fef298c56
