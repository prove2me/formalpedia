-- Prove2me | Theorems.hex_26.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_algebraMap_not_mem_prime_9ad8cad6ef0f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_algebraMap_not_mem_prime_9ad8cad6ef0f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:55:22.342972+00:00
-- url     : https://prove2.me/theorems/26300f26-bedb-5f33-b961-2bb05a1b35b8
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization algebra Map not mem prime 9ad8cad6ef0f: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization algebra Map not me
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization algebra Map not mem prime 9ad8cad6ef0f construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization algebra Map not mem prime 9ad8cad6ef0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PModelWithBaseLoc.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PModelWithBaseLoc.lean#L52-L58

import Mathlib
import Definitions.hex_f7.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraRest
import Definitions.hex_76.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsMulMemAdjoinOfIsLocalization
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
import Definitions.hex_72.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelWithBaseLoc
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts)
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
  {S' : Type} [CommRing S'] [Algebra S S'] [Algebra S' Ω] [IsScalarTower S S' Ω]
  (M : Submonoid S) [IsLocalization M S']

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_algebraMap_not_mem_prime_9ad8cad6ef0f {m : S} (hm : m ∈ M) (A' : Subalgebra S' Ω) (p' : Ideal A')
    (hp' : p'.IsPrime) : (⟨algebraMap S Ω m, (algebraMap_mem_units M hm A').2.1⟩ : A') ∉ p' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«algebraMap_not_mem_prime» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_algebraMap_not_mem_prime_9ad8cad6ef0f
