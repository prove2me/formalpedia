-- Prove2me | Theorems.hex_3b.hex_56.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_locAlg_06bbaa9e70cf
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_locAlg_06bbaa9e70cf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:26:15.32813+00:00
-- url     : https://prove2.me/theorems/3b56eff9-84eb-500a-a1fa-fd430655c766
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem loc Alg 06bbaa9e70cf: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem loc Alg 06bbaa9e70cf
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem loc Alg 06bbaa9e70cf construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem loc Alg 06bbaa9e70cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L59-L60

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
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
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_locAlg_06bbaa9e70cf {A : Subalgebra S Ω} {p : Ideal A} [p.IsPrime] {z : Ω} :
    z ∈ locAlg A p ↔ z ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_locAlg» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_locAlg_06bbaa9e70cf
