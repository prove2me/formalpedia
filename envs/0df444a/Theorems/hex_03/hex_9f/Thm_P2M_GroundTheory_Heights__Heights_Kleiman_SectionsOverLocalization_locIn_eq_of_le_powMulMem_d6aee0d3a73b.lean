-- Prove2me | Theorems.hex_03.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_eq_of_le_powMulMem_d6aee0d3a73b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_eq_of_le_powMulMem_d6aee0d3a73b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:07:51.464381+00:00
-- url     : https://prove2.me/theorems/039fb317-396e-5ed7-8749-71a27d730be1
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc In eq of le pow Mul Mem d6aee0d3a73b: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc In eq of le
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc In eq of le pow Mul Mem d6aee0d3a73b construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc In eq of le pow Mul Mem d6aee0d3a73b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsSumEqOneOfMulEqOne.lean#L16-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsSumEqOneOfMulEqOne.lean#L16-L47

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_eq_of_le_powMulMem_d6aee0d3a73b {A B : Subalgebra S Ω} (hAB : A ≤ B) {e : Ω} (he : e ∈ A)
    (hB : B ≤ powMulMem A e he) (P : Ideal B) (hP : P.IsPrime) (heP : (⟨e, hAB he⟩ : B) ∉ P) :
    IndefiniteRowSideFullHecke.Kleiman2.locIn B P = IndefiniteRowSideFullHecke.Kleiman2.locIn A (P.comap (Subalgebra.inclusion hAB)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«locIn_eq_of_le_powMulMem» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_eq_of_le_powMulMem_d6aee0d3a73b
