-- Prove2me | Theorems.hex_27.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_isPrime_locIn_eq_56c8b67fc81f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_isPrime_locIn_eq_56c8b67fc81f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:07:58.589302+00:00
-- url     : https://prove2.me/theorems/272753ad-198f-5492-8274-7f6486e7bb36
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists is Prime loc In eq 56c8b67fc81f: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists is Prime lo
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists is Prime loc In eq 56c8b67fc81f construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists is Prime loc In eq 56c8b67fc81f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsSumEqOneOfMulEqOne.lean#L49-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsSumEqOneOfMulEqOne.lean#L49-L117

import Mathlib
import Definitions.hex_2a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraTer
import Definitions.hex_d8.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemClosureOfMemChartRing
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_isPrime_locIn_eq_56c8b67fc81f {A B : Subalgebra S Ω} (hAB : A ≤ B) {e : Ω} (he : e ∈ A)
    (hB : B ≤ powMulMem A e he) (p : Ideal A) (hp : p.IsPrime) (hep : (⟨e, he⟩ : A) ∉ p) :
    ∃ P : Ideal B, P.IsPrime ∧ IndefiniteRowSideFullHecke.Kleiman2.locIn B P = IndefiniteRowSideFullHecke.Kleiman2.locIn A p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_isPrime_locIn_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_isPrime_locIn_eq_56c8b67fc81f
