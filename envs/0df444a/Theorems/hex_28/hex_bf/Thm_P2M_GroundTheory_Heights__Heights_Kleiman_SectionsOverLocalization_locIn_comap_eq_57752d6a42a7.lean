-- Prove2me | Theorems.hex_28.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_comap_eq_57752d6a42a7
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_comap_eq_57752d6a42a7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:20:50.473632+00:00
-- url     : https://prove2.me/theorems/28bfbc46-a48f-547d-b60b-36022f322ec5
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc In comap eq 57752d6a42a7: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc In comap eq 57752d6a42a7
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc In comap eq 57752d6a42a7 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc In comap eq 57752d6a42a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L140-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L140-L167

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_comap_eq_57752d6a42a7 (A T : Subalgebra S Ω) (p : Ideal A) [hp : p.IsPrime] (hT : T ≤ locAlg A p)
    (hA : ∀ a ∈ A, a ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn T ((locMax A p).comap (Subalgebra.inclusion hT))) :
    IndefiniteRowSideFullHecke.Kleiman2.locIn T ((locMax A p).comap (Subalgebra.inclusion hT)) = IndefiniteRowSideFullHecke.Kleiman2.locIn A p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«locIn_comap_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_comap_eq_57752d6a42a7
